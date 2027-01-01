"""Guard an interrupted main build and isolate the proof verifier."""
import argparse
from datetime import datetime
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
    base = 'https://api.github.com/repos/' + REPO + '/'
    url = base + (path if path.startswith('commits/') else 'actions/' + path)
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


PRIOR_RUN = 52756411010
PRIOR_HEAD = '3fabe64811e766ac341ef6cd6007e47ccd03cc24'
UNUSED_HEADS = ('84750559a60303c933f7e7443d651712e8856f25',
                '513f9d3cb1d0291d7b38cd9960de3788bbc916ca',
                '90f6c4dc304b2a14cf5bcfcb5f8c4e94d6c5bb84')
WORKFLOW = '.github/workflows/resume-proofs.yml'
GUARD = 'Confirm independent build and previous attempts'
RESTORE = 'Restore only the exact interrupted build'
MATCH = 'Refuse an empty or partial key match'
BROAD = 'Restore previous build checkpoint'
COMPILE = 'Build all sources and recheck their traces'
SAVE = 'Keep progress after a timeout or failure'


def builds(head):
    data = get(f'runs?head_sha={head}&per_page=100')
    rows = data['workflow_runs']
    require(data['total_count'] == len(rows), 'Incomplete build history')
    return [r for r in rows if r['name'] in ('Lean', 'Continue from checkpoint')
            or r['path'] in ('.github/workflows/lean.yml', WORKFLOW)]


def check_run(row, rid, head, event, attempt):
    original = rid == RUN
    require(row['id'] == rid and row['head_sha'] == head and row['head_branch'] == 'main'
            and row['repository']['full_name'] == row['head_repository']['full_name'] == REPO
            and row['event'] == event and row['run_attempt'] == attempt
            and row['path'] == ('.github/workflows/lean.yml' if original else WORKFLOW)
            and row['name'] == ('Lean' if original else 'Continue from checkpoint'),
            'Unexpected build identity or attempt')


def failed_build(rid, head, attempt):
    data = get(f'runs/{rid}/attempts/{attempt}/jobs?per_page=100')
    jobs = data['jobs']
    require(len(jobs) == data['total_count'] and all(
        j['run_id'] == rid and j['run_attempt'] == attempt and j['head_sha'] == head
        and j['status'] == 'completed' for j in jobs), 'Incomplete or inconsistent job history')
    if attempt == 1:
        require([j['conclusion'] for j in jobs if j['name'] == 'verify / audit'] == ['success'],
                'Expected a successful original audit')
    matched = [j for j in jobs if j['name'] == 'verify / build']
    require(len(matched) == 1 and matched[0]['conclusion'] == 'failure', 'No unique failed build')
    return matched[0]


def check_steps(job, failure, expected):
    steps = job['steps']
    require([s['name'] for s in steps if s['conclusion'] == 'failure'] == [failure]
            and all([s['conclusion'] for s in steps if s['name'] == key] == [value]
                    for key, value in expected.items()), 'Unexpected build steps')


def closed_history():
    original = get(f'runs/{RUN}')
    check_run(original, RUN, BUILD, 'push', 1)
    require(original['status'] == 'completed' and original['conclusion'] == 'failure',
            'Original main run changed')
    job = failed_build(RUN, BUILD, 1)
    require(job['id'] == 163149882338, 'Unexpected original build')
    check_steps(job, COMPILE, {SAVE: 'skipped', 'Complete job': 'success'})
    previous = builds(PRIOR_HEAD)
    require(len(previous) == 1, 'Missing or ambiguous previous continuation')
    check_run(previous[0], PRIOR_RUN, PRIOR_HEAD, 'workflow_run', 1)
    require(previous[0]['status'] == 'completed' and previous[0]['conclusion'] == 'failure',
            'Previous continuation has not closed')
    job = failed_build(PRIOR_RUN, PRIOR_HEAD, 1)
    require(job['id'] == 163288192151, 'Unexpected previous build')
    check_steps(job, 'Confirm a clean timeout with a saved checkpoint',
                dict.fromkeys((RESTORE, MATCH, BROAD, COMPILE, SAVE), 'skipped'))
    for head in UNUSED_HEADS:
        require(not builds(head), 'An earlier NYLL subset revision has already started')


SAVED_CONFIG = 'c69b66564ee1aa717fb78676f7bd19d9b2e81c082d8f2327393ef3a9699204a5'
CLOSED_RUN = 52862176738
CLOSED_HEAD = '80d41a9a6d363dc1278f22495b9f253738b57641'
CLOSED_PREFIX = f'nyll437-{SAVED_CONFIG}-{CLOSED_HEAD}-{CLOSED_RUN}-'


def check_interruption():
    """Attempt six exhausted the hosted runner disk before it could save."""
    rows = builds(CLOSED_HEAD)
    require(len(rows) == 1, 'Unexpected manual build history')
    check_run(rows[0], CLOSED_RUN, CLOSED_HEAD, 'workflow_dispatch', 6)
    require(rows[0]['status'] == 'completed' and rows[0]['conclusion'] == 'failure',
            'Previous recovery has not failed')
    lost = failed_build(CLOSED_RUN, CLOSED_HEAD, 6)
    states = {s['name']: s['status'] for s in lost['steps']}
    results = {s['name']: s['conclusion'] for s in lost['steps']}
    require(lost['id'] == 164273682659 and states.get(COMPILE) == 'in_progress'
            and states.get(SAVE) == 'pending' and all(results.get(k) == 'success'
                for k in (GUARD, RESTORE, MATCH)) and results.get(BROAD) == 'skipped',
            'Unexpected interruption point')
    data = get('caches?ref=refs%2Fheads%2Fmain&key=' + CLOSED_PREFIX)
    cached = data['actions_caches']
    latest = [c for c in cached if c['key'] == CLOSED_PREFIX + '5']
    require(len(cached) == data['total_count'] and all(
        c['key'] in {CLOSED_PREFIX + str(n) for n in range(1, 6)} for c in cached)
        and len(latest) == 1 and latest[0]['id'] == 13047844712
        and latest[0]['size_in_bytes'] == 5695888258, 'Missing or superseded saved build')


def checkpoint():
    """Resume a confirmed checkpoint, including on the first attempt."""
    env = os.environ
    run, head, attempt = int(env['GITHUB_RUN_ID']), env['GITHUB_SHA'], int(env['GITHUB_RUN_ATTEMPT'])
    require(env['GITHUB_REPOSITORY'] == REPO and env['GITHUB_REF'] == 'refs/heads/main'
            and env['GITHUB_EVENT_NAME'] == 'workflow_dispatch' and attempt >= 1
            and run not in (RUN, PRIOR_RUN, CLOSED_RUN) and head not in (*UNUSED_HEADS, PRIOR_HEAD, BUILD)
            and re.fullmatch('[0-9a-f]{40}', head) and env['CONFIG_HASH'] == SAVED_CONFIG,
            'Expected a dedicated manual main recovery')
    commit = get(f'commits/{head}?per_page=100')
    paths = {'.github/workflows/proof-check.yml', '.github/scripts/resume_proofs.py'}
    require(commit['sha'] == head and [p['sha'] for p in commit['parents']] == [CLOSED_HEAD]
            and len(commit['files']) == len(paths) and {f['filename'] for f in commit['files']} == paths
            and all(f['status'] == 'modified' for f in commit['files']), 'Unexpected recovery commit')
    closed_history()
    current = builds(head)
    require(len(current) == 1, 'Ambiguous independent build')
    check_run(current[0], run, head, 'workflow_dispatch', attempt)
    prefix = f"nyll437-{env['CONFIG_HASH']}-{head}-{run}-"
    if attempt == 1:
        check_interruption()
        run, head, prefix, prev = CLOSED_RUN, CLOSED_HEAD, CLOSED_PREFIX, 5
    else:
        prev = attempt - 1
    job = failed_build(run, head, prev)
    check_steps(job, COMPILE, {GUARD: 'success', RESTORE: 'success', MATCH: 'success',
                               BROAD: 'skipped', SAVE: 'success'})
    step, = [s for s in job['steps'] if s['name'] == COMPILE]
    elapsed = datetime.fromisoformat(step['completed_at']) - datetime.fromisoformat(step['started_at'])
    key = prefix + str(prev)
    log = re.sub(r'\x1b\[[0-9;]*m', '', get(f"jobs/{job['id']}/logs", raw=True))
    require(255 * 60 - 2 <= elapsed.total_seconds() <= 258 * 60
            and re.search(r'\btimeout --kill-after=2m 255m lake\b', log)
            and re.findall(r'Process completed with exit code (\d+)\.', log) == ['124']
            and re.findall(r'Cache saved with key:\s*(\S+)', log) == [key]
            and not re.search(r'(?i)(?:\berror: |no space left|out of memory|failed to save|\u2716 \[)', log),
            'No clean 255-minute timeout and exact checkpoint')
    if attempt == 1:
        require(job['id'] == 164157288600 and
                hashlib.sha256(log.replace('\r\n', '\n').encode()).hexdigest() ==
                '97aa6d9f21325cb7ba8b85701050e496e6abd8f35b0383342fd82f0c3b0ec22c',
                'Last saved attempt changed')
    expected = CLOSED_PREFIX + '5' if attempt == 2 else prefix + str(prev - 1)
    recovered = re.findall(r'Exact saved checkpoint (\S+) [1-9]\d*\b', log)
    counts = re.findall(r'Restored modules with traces: ([1-9]\d*)\b', log)
    reused = re.findall(r'Reused all ([1-9]\d*) previous objects without changes', log)
    require(recovered == [expected] and len(counts) == 1 and counts == reused,
            'Previous attempt did not preserve completed objects')
    rows = get('caches?ref=refs%2Fheads%2Fmain&key=' + key)
    matches = [c for c in rows['actions_caches'] if c['key'] == key
               and c['ref'] == 'refs/heads/main' and c['size_in_bytes'] > 0]
    require(len(rows['actions_caches']) == rows['total_count'] and len(matches) == 1,
            'Exact checkpoint missing, ambiguous or evicted')
    if attempt == 1:
        require(matches[0]['id'] == 13047844712 and matches[0]['size_in_bytes'] == 5695888258,
                'Last saved checkpoint changed during lookup')
    print('Exact saved checkpoint', key, matches[0]['size_in_bytes'], flush=True)
    with open(env['GITHUB_OUTPUT'], 'a') as f:
        print('key=' + key, file=f)


def restored():
    roots = [Path('.lake/build/lib/lean'), Path('.lake/packages/Stacks/.lake/build/lib/lean')]
    completed = [p for root in roots for p in root.rglob('*.olean') if p.with_suffix('.trace').is_file()]
    require(completed, 'No completed modules in the saved checkpoint; refusing a clean build')
    require(len(completed) >= 19135, 'Incomplete checkpoint')
    print('Restored modules with traces:', len(completed), flush=True)
    Path('tmp').mkdir(exist_ok=True)
    Path('tmp/restored.json').write_text(json.dumps({str(p): p.stat().st_mtime_ns for p in completed}))


def unchanged():
    before = json.loads(Path('tmp/restored.json').read_bytes())
    changed = [p for p, stamp in before.items() if not Path(p).is_file() or Path(p).stat().st_mtime_ns != stamp]
    require(not changed, 'Previously completed objects changed: ' + repr(changed[:4]))
    print('Reused all', len(before), 'previous objects without changes')


def release_setup_inputs():
    """Drop only the transient --setup files on this disposable runner."""
    root = Path.cwd()
    require(os.environ.get('RUNNER_ENVIRONMENT') == 'github-hosted'
            and os.environ.get('GITHUB_REPOSITORY') == REPO
            and os.environ.get('GITHUB_REF') == 'refs/heads/main'
            and root == Path(os.environ['GITHUB_WORKSPACE']).resolve(), 'Unexpected compiler workspace')
    entries = []
    for base in (root / '.lake/build/ir', root / '.lake/packages/Stacks/.lake/build/ir'):
        require(base.resolve(strict=True) == base and base.is_dir() and not base.is_mount(),
                'Unexpected compiler scratch root')
        for file in base.rglob('*.setup.json'):
            require(file.resolve(strict=True) == file and file.is_file() and not file.is_symlink()
                    and file.stat().st_nlink == 1, 'Unexpected setup file')
            entries.append((file, file.stat().st_size))
    for file, _ in entries:
        file.unlink()
    print('Released compiler-only setup inputs:', len(entries), 'bytes:', sum(n for _, n in entries),
          flush=True)


def release_mathlib():
    """Free only this hosted job's disposable dependency output after compilation."""
    import shutil
    root = Path.cwd()
    cache = root / '.lake/packages/mathlib/.lake/build'
    require(os.environ.get('RUNNER_ENVIRONMENT') == 'github-hosted'
            and os.environ.get('GITHUB_REPOSITORY') == REPO
            and root == Path(os.environ['GITHUB_WORKSPACE']).resolve()
            and cache.resolve(strict=True) == cache and cache.is_dir()
            and not cache.is_mount() and shutil.rmtree.avoids_symlink_attacks,
            'Unsafe dependency output path')
    for output in (root / '.lake/build', root / '.lake/packages/Stacks/.lake/build'):
        require(output.resolve(strict=True) == output and output.is_dir(), 'Unexpected object path')
    shutil.rmtree(cache)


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
    raise RuntimeError('Hosted verifier memory isolation unavailable')


if __name__ == '__main__':
    operations = {'release-setup': release_setup_inputs, 'checkpoint': checkpoint, 'plan': plan_guard, 'restored': restored,
                  'unchanged': unchanged, 'isolate': run_isolated, 'verify': verify, 'release-mathlib': release_mathlib}
    if len(sys.argv) != 2 or sys.argv[1] not in operations:
        raise SystemExit('Expected a checkpoint or proof verification operation')
    sys.exit(operations[sys.argv[1]]())
