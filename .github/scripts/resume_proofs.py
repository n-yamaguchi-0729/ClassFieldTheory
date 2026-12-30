"""Guard an interrupted main build and isolate the proof verifier."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess as sp
import sys
import threading
import time
import urllib.request

REPO = 'n-yamaguchi-0729/ClassFieldTheory'
BUILD = 'dd419794688e2488517cf29d1ea60e7dc0a3689f'
RUN = 52715681635
PLAN = 'ee6980ecd756ec83b2f61eaea6f386c3f1f6b380f79716f8610574d7dd999fbc'
V = Path('.github/scripts/publication/verification')
TEMP = Path(os.getenv('RUNNER_TEMP', '/tmp'))
OUTPUT = Path('tmp/checks')
SHARD = os.getenv('GROUP_NAME', '')
SHARDS = {f'check-{n:02}' for n in range(1, 138)}


def require(ok, msg):
    if not ok:
        raise RuntimeError(msg)


def get(path, raw=False):
    url = 'https://api.github.com/repos/' + REPO + '/actions/' + path
    for attempt in range(4):
        req = urllib.request.Request(url, headers={'User-Agent': 'NYLL-checkpoint'})
        req.add_unredirected_header('Authorization', 'Bearer ' + os.environ['GH_TOKEN'])
        try:
            with urllib.request.urlopen(req, timeout=90) as response:
                return response.read().decode('utf8', 'replace') if raw else json.load(response)
        except OSError:
            if attempt == 3:
                raise
            time.sleep(3 * (attempt + 1))


def plan_guard():
    p = json.loads(Path('tmp/evidence/plan.json').read_bytes())
    require(p.pop('commit') == os.environ['GITHUB_SHA'], 'Checkout mismatch')
    fingerprint = hashlib.sha256(json.dumps(p, sort_keys=True, separators=(',', ':')).encode()).hexdigest()
    require(fingerprint == PLAN, 'Inputs, entry points or scope coverage differ from the original main run')


PARENT = 'bb950d7855c04d8e43a67ef2b95b200165d70122'
ORIGIN = 'n-yamaguchi-0729/NYLL'


def subset_guard():
    env = os.environ
    require(env['GITHUB_REPOSITORY'] == REPO and env['GITHUB_REF'] == 'refs/heads/main'
            and env['GITHUB_EVENT_NAME'] == 'workflow_dispatch' and env['GITHUB_RUN_ATTEMPT'] == '1',
            'Only a single main recovery may import the NYLL subset')
    current = env['GITHUB_SHA']
    active = get(f'workflows/resume-proofs.yml/runs?head_sha={current}&per_page=100')
    require(active['total_count'] == 1 and active['workflow_runs'][0]['id'] == int(env['GITHUB_RUN_ID']),
            'Ambiguous recovery')
    for superseded in ('84750559a60303c933f7e7443d651712e8856f25', '513f9d3cb1d0291d7b38cd9960de3788bbc916ca'):
        history = get(f'runs?head_sha={superseded}&per_page=100')
        require(history['total_count'] == len(history['workflow_runs']) and
                all(r['name'] not in ('Lean', 'Continue from checkpoint') and
                    r['path'] not in ('.github/workflows/lean.yml', '.github/workflows/resume-proofs.yml')
                    for r in history['workflow_runs']), 'An earlier subset revision has already started')
    run = get(f'runs/{RUN}')
    require(run['head_sha'] == BUILD and run['head_branch'] == 'main' and run['event'] == 'push'
            and run['name'] == 'Lean' and run['head_repository']['full_name'] == REPO
            and run['conclusion'] == 'failure' and run['run_attempt'] == 1, 'Original run changed')
    job = get('jobs/163149882338')
    steps = {s['name']: s['conclusion'] for s in job['steps']}
    require(job['run_id'] == RUN and job['head_sha'] == BUILD and job['name'] == 'verify / build'
            and job['conclusion'] == 'failure' and steps.get('Build all sources and recheck their traces') == 'failure'
            and steps.get('Keep progress after a timeout or failure') == 'skipped'
            and steps.get('Complete job') == 'success', 'Unexpected original failure')
    previous = get('workflows/resume-proofs.yml/runs?head_sha=3fabe64811e766ac341ef6cd6007e47ccd03cc24&per_page=100')
    require(previous['total_count'] == len(previous['workflow_runs']), 'Missing run history')
    for r in previous['workflow_runs']:
        require(r['status'] == 'completed' and r['run_attempt'] == 1 and r['conclusion'] in ('failure', 'skipped'),
                'Previous continuation is not closed')
        jobs = get(f"runs/{r['id']}/jobs?per_page=100")
        require(jobs['total_count'] == len(jobs['jobs']), 'Incomplete job list')
        for j in jobs['jobs']:
            if j['name'] == 'verify / build':
                records = {s['name']: s['conclusion'] for s in j['steps']}
                require(j['conclusion'] == 'skipped' or
                        (j['conclusion'] == 'failure' and records.get('Build all sources and recheck their traces') == 'skipped'
                         and records.get('Restore only the exact interrupted build') == 'skipped'),
                        'Previous continuation reached compilation')
    require(re.fullmatch('[0-9a-f]{64}', env['MANIFEST_SHA']), 'Missing manifest checksum')


def download_subset():
    import shutil
    url = f'https://github.com/{ORIGIN}/releases/download/cache-{PARENT}-linux-x86_64/'
    manifest = TEMP / 'nyll-manifest.json'
    archive = TEMP / 'nyll.tar.zst'

    def fetch(name, output, expected):
        require(re.fullmatch('[0-9a-f]{64}', expected), 'Invalid expected digest')
        sp.run(['curl', '-fsSL', '--proto', '=https', '--retry', '4', '--retry-all-errors',
                '--max-time', '1500', '-o', str(output), url + name], check=True)
        with output.open('rb') as f:
            require(hashlib.file_digest(f, 'sha256').hexdigest() == expected, 'Downloaded asset changed')

    fetch('cache-manifest.json', manifest, os.environ['MANIFEST_SHA'])
    data = json.loads(manifest.read_bytes())
    require(data['repository'] == ORIGIN and data['commit'] == data['build_commit'] == PARENT
            and data['platform'] == 'linux-x86_64' and data['lean_toolchain'] == Path('lean-toolchain').read_text().strip()
            and data['archive'] == 'objects.tar.zst' and data['modules'] == {'Nyll': 21957, 'Stacks': 30801}
            and data['dependencies']['mathlib'] == 'b19a33db3379b26e9dd8e640ee93c4f0548fca0a'
            and data['dependencies']['Stacks'] == 'eb0a4de82637b391b4d9847df34c25de628507db', 'Unexpected donor')
    with archive.open('xb') as dest:
        for idx, part in enumerate(data['assets'], 1):
            name = 'objects.tar.zst' if len(data['assets']) == 1 else f'objects.tar.zst.part-{idx:03d}'
            require(part['name'] == name, 'Invalid archive sequence')
            tmp = TEMP / name
            fetch(name, tmp, part['sha256'])
            with tmp.open('rb') as f:
                shutil.copyfileobj(f, dest, 4 * 1024 * 1024)
            tmp.unlink()
    with archive.open('rb') as f:
        require(hashlib.file_digest(f, 'sha256').hexdigest() == data['sha256'], 'Archive digest changed')
    print('Verified public NYLL donor:', PARENT, data['sha256'], flush=True)
    return archive


def scope(stack_root=Path('.lake/packages/Stacks')):
    # Check the exact public source closure, including all transitive Stacks imports.
    sys.path.insert(0, str(Path('.github/scripts/publication/ci_templates').resolve()))
    import generate_manifest
    generate_manifest.BODY_COMMANDS.add('add_to_stacks')
    files = [p for p in Path('Nyll').rglob('*.lean') if p.as_posix() != 'Nyll/All.lean']
    modules = {'.'.join(p.with_suffix('').parts) for p in files}
    stacks = set()
    def collect(file):
        return {n for n, _, _ in generate_manifest.header_imports(file.read_text()) if n.startswith('Stacks')}
    pending = set()
    for file in files:
        pending.update(collect(file))
    while pending:
        key = pending.pop()
        if key in stacks:
            continue
        stacks.add(key)
        pending.update(collect(stack_root / (key.replace('.', '/') + '.lean')) - stacks)
    def digest(names):
        return hashlib.sha256(('\n'.join(sorted(names)) + '\n').encode()).hexdigest()
    require(len(modules) == 7388 and digest(modules) == 'b363118130d195893e0c8bebe361fb2b44c4e95ea281710be38c817ae5bee2d6',
            'Unexpected local module set')
    require(len(stacks) == 18431 and digest(stacks) == '5cad622755f2157b47d41b4f78be023b35d68e4033611eb887c7cdef1a90e848',
            'Unexpected Stacks dependency closure')
    return modules, stacks


def select_file(path, modules, stacks):
    from pathlib import PurePosixPath
    p = PurePosixPath(path)
    require(not p.is_absolute() and '..' not in p.parts, 'Unsafe cache path')
    roots = [('.lake/build/', modules), ('.lake/packages/Stacks/.lake/build/', stacks)]
    for root, names in roots:
        for prefix in [root + 'lib/lean/', root + 'ir/']:
            if path.startswith(prefix):
                relative = path[len(prefix):]
                stem = relative.split('.', 1)[0].replace('/', '.')
                return stem in names and re.fullmatch(r'[a-zA-Z0-9_\x27\-\.]+', p.name) is not None
    return False


def subset():
    import tarfile
    import shutil
    modules, stacks = scope()
    archive = download_subset()
    with sp.Popen(['zstd', '-dc', str(archive)], stdout=sp.PIPE) as proc:
        with tarfile.open(mode='r|', fileobj=proc.stdout, bufsize=1024 * 1024) as tar:
            for member in tar:
                require(member.isfile() or member.isdir(), 'Unexpected archive member')
                if not member.isfile() or not select_file(member.name, modules, stacks):
                    continue
                path = Path(member.name)
                path.parent.mkdir(exist_ok=True, parents=True)
                require(path.resolve().is_relative_to(Path.cwd()), 'Path escaped workspace')
                with tar.extractfile(member) as source, path.open('xb') as dest:
                    shutil.copyfileobj(source, dest, 1024 * 1024)
                os.utime(path, (member.mtime, member.mtime))
        while proc.stdout.read(1024 * 1024):
            pass
        require(proc.wait() == 0, 'Decompression failed')
    archive.unlink()
    for directory, names in [('.lake/build', modules), ('.lake/packages/Stacks/.lake/build', stacks)]:
        root = Path(directory) / 'lib/lean'
        objects = {'.'.join(p.relative_to(root).with_suffix('').parts) for p in root.rglob('*.olean')}
        require(objects == names, 'Missing or extra objects')
        print('Restored', len(objects), 'modules from NYLL for', directory, flush=True)
    restored()
    require(len(json.loads(Path('tmp/restored.json').read_bytes())) == len(modules) + len(stacks),
            'Missing module traces')


def restored():
    roots = [Path('.lake/build/lib/lean'), Path('.lake/packages/Stacks/.lake/build/lib/lean')]
    completed = [p for root in roots for p in root.rglob('*.olean') if p.with_suffix('.trace').is_file()]
    require(completed, 'No completed modules in the saved checkpoint; refusing a clean build')
    print('Restored modules with traces:', len(completed), flush=True)
    Path('tmp').mkdir(exist_ok=True)
    Path('tmp/restored.json').write_text(json.dumps({str(p): p.stat().st_mtime_ns for p in completed}))


def unchanged():
    before = json.loads(Path('tmp/restored.json').read_bytes())
    changed = [p for p, stamp in before.items() if not Path(p).is_file() or Path(p).stat().st_mtime_ns != stamp]
    require(not changed, 'Previously completed objects changed: ' + repr(changed[:4]))
    print('Reused all', len(before), 'previous objects without changes')


def snapshot():
    values = {row.split(':')[0]: int(row.split()[1]) * 1024
              for row in Path('/proc/meminfo').read_text().splitlines()
              if row.startswith(('MemAvailable:', 'SwapFree:', 'SwapTotal:'))}
    directory = Path('/sys/fs/cgroup')
    for line in Path('/proc/self/cgroup').read_text().splitlines():
        if line.startswith('0::') and (directory / line[3:].lstrip('/')).is_dir():
            directory = directory / line[3:].lstrip('/')
            break
    for key in ['memory.current', 'memory.high', 'memory.max', 'memory.peak',
                'memory.swap.current', 'memory.events', 'memory.pressure']:
        path = directory / key
        if path.is_file():
            values[key] = path.read_text().strip().replace('\n', ' ')
    values['utc'] = time.strftime('%Y-%m-%dT%H:%M:%SZ', time.gmtime())
    values['stage'] = next((k for k in ['replay', 'nanoda', 'coverage', 'export', 'selection',
                                         'inventory', 'build'] if (OUTPUT / (k + '.json')).exists()), 'init')
    print('Runner resources:', json.dumps(values), flush=True)
    with Path('tmp/resources.log').open('a') as f:
        print(json.dumps(values), file=f)


def no_build(command):
    require(command[:5] == ['lake', '--no-ansi', '--rehash', '--wfail', 'build']
            and len(command) > 5 and all(x.startswith('+') for x in command[5:]),
            'Unexpected Lake invocation')
    return [*command[:3], '--no-build', *command[3:]]


def verify():
    """Use all seven upstream stages. The only command change forbids compilation."""
    sys.path.insert(0, str(V.resolve()))
    from verify import Pipeline

    class CachedPipeline(Pipeline):
        def stage(self, name, command=None, **options):
            if name == 'build':
                command = no_build(command)
                print('Read-only Lake check:', command[:6], flush=True)
            result = super().stage(name, command, **options)
            if name == 'coverage':
                # All inventory records have been sealed and validated.
                import gc
                self.inventory = {}
                self.summary = {}
                gc.collect()
            return result

    tools = TEMP / 'tools'
    args = argparse.Namespace(package_root=Path.cwd(), manifest=Path('tmp/evidence/modules.json'),
                              config=Path('.github/scripts/proof-manifest-config.json'),
                              output=OUTPUT, shard=SHARD, phase='full', nanoda_threads=1,
                              exporter_checkout=tools / 'lean4export',
                              nanoda_checkout=tools / 'nanoda_lib',
                              nanoda_binary=tools / 'nanoda_lib/target/release/nanoda_bin')
    stop = threading.Event()

    def monitor():
        while not stop.wait(30):
            snapshot()

    snapshot()
    watcher = threading.Thread(target=monitor, daemon=True)
    watcher.start()
    try:
        return CachedPipeline(args).execute()
    finally:
        stop.set()
        watcher.join()
        snapshot()


def isolation_available():
    controllers = Path('/sys/fs/cgroup/cgroup.controllers')
    return (Path('/run/systemd/system').is_dir() and controllers.is_file()
            and 'memory' in controllers.read_text().split())


def run_isolated():
    """Reserve memory for the hosted runner and keep diagnostics outside the verifier."""
    require(os.getenv('RUNNER_ENVIRONMENT') == 'github-hosted' and SHARD in SHARDS,
            'Expected a hosted runner and a valid group')
    total = int(Path('/proc/meminfo').read_text().splitlines()[0].split()[1]) * 1024
    cmd = [sys.executable, str(Path(__file__).resolve()), 'verify']
    snapshot()
    # Limit the unprivileged verifier separately so the runner can report failures.
    if isolation_available():
        high = total * 78 // 100
        hard = total - 2 * 1024**3
        require(hard > high, 'Insufficient runner memory')
        unit = 'proof-' + SHARD
        options = ['sudo', 'systemd-run', '--quiet', '--wait', '--pipe', '--collect',
                   '--uid=' + str(os.getuid()), '--gid=' + str(os.getgid()),
                   '--working-directory=' + str(Path.cwd()), '-p', 'MemoryAccounting=yes',
                   '-p', 'LimitSTACK=67108864', '-p', 'Nice=5']
        env = {k: os.environ[k] for k in ('PATH', 'HOME', 'USER', 'RUNNER_TEMP', 'GROUP_NAME',
               'LANG', 'ELAN_HOME', 'MATHLIB_CACHE_DIR', 'PYTHONDONTWRITEBYTECODE',
               'RUST_BACKTRACE', 'LEAN_NUM_THREADS', 'GITHUB_WORKSPACE') if k in os.environ}
        options += ['--setenv=' + key + '=' + value for key, value in env.items()]
        probe = ('cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup); '
                     'test "$(cat "$cg/memory.high")" = "$1" && test "$(cat "$cg/memory.max")" = "$2"')
        page = os.sysconf('SC_PAGE_SIZE')
        high -= high % page
        hard -= hard % page
        options.extend(['-p', 'MemoryHigh=' + str(high), '-p', 'MemoryMax=' + str(hard)])
        if sp.run([*options, '/bin/sh', '-ec', probe, 'probe', str(high), str(hard)]).returncode == 0:
            print('Isolated verifier; memory.high', high, 'memory.max', hard, flush=True)
            rc = sp.run([*options, '--unit=' + unit, *cmd]).returncode
            sp.run(['sudo', 'journalctl', '--no-pager', '-u', unit + '.service', '-n', '15'])
            return rc
    print('Memory isolation unavailable; using low priority with host telemetry.', flush=True)
    return sp.run(['nice', '-n', '5', *cmd]).returncode


if __name__ == '__main__':
    operations = {'guard': subset_guard, 'subset': subset, 'plan': plan_guard, 'restored': restored,
                  'unchanged': unchanged, 'isolate': run_isolated, 'verify': verify}
    if len(sys.argv) != 2 or sys.argv[1] not in operations:
        raise SystemExit('Expected a checkpoint or proof verification operation')
    sys.exit(operations[sys.argv[1]]())
