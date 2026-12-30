# Class field theory

[![Lean verification](https://github.com/n-yamaguchi-0729/ClassFieldTheory/actions/workflows/lean.yml/badge.svg?branch=main)](https://github.com/n-yamaguchi-0729/ClassFieldTheory/actions/workflows/lean.yml)
[![Lean 4.37.0](https://img.shields.io/badge/Lean-4.37.0-235E77)](lean-toolchain)
[![Apache 2.0](https://img.shields.io/badge/License-Apache%202.0-4B6A54)](LICENSE)

[Mathematical guide](https://n-yamaguchi-0729.github.io/NYLL/libraries/class-field-theory/) · [Entry points](Nyll/All.lean) · [Full NYLL collection](https://github.com/n-yamaguchi-0729/NYLL) · [Source browser](https://n-yamaguchi-0729.github.io/NYLL/browse/)

This Lean library studies abelian extensions of local and global fields and
finite étale covers of higher-dimensional schemes. The comparison starts
with the Artin map on cycles. Over the integers the arithmetic class group
maps onto the abelianized fundamental group. Over a finite field the degree
controls which elements lie in the image.

## Higher-dimensional class field theory

### [Kerz–Schmidt reciprocity over the integers](Nyll/ClassFieldTheory/HigherDimensional/Mixed/MainTheorem.lean#L38)

The Wiesend class group modulo its identity component is topologically isomorphic to the abelianized étale fundamental group. The open subgroups are precisely the norm groups of connected finite étale covers, and all have finite index. Each such cover has a maximal abelian subcover with the same norm group.

X is connected and regular, flat, separated and of finite type over Spec ℤ. Choose a geometric point of X. The reciprocity map uses arithmetic Frobenius. The theorem imposes no splitting condition at the real places.

### [Kerz–Schmidt reciprocity over a finite field](Nyll/ClassFieldTheory/HigherDimensional/Wiesend/GeometricReciprocity.lean#L30)

Reciprocity induces a topological isomorphism in degree zero after quotienting by the identity component. Norms of connected finite étale covers are exactly the open subgroups of finite index. An open subgroup has finite index precisely when its degrees form a nonzero subgroup of ℤ.

X is smooth, connected, separated and of finite type over a finite field k. There must be an étale map D → X and a proper k-morphism D → Z to a smooth curve, smooth on a nonempty open of D. Choose a geometric point of X.

### [Inverting Wiesend reciprocity over a finite field](Nyll/ClassFieldTheory/HigherDimensional/Wiesend/ComponentArithmetic.lean#L63)

The separated Wiesend class group is the fiber product of the abelianized fundamental group and the discrete integers over the profinite integers. The inverse takes a Galois class together with its integral degree. A class occurs in the image precisely when its profinite degree is an integer.

X is smooth and integral over a finite field. The declaration takes a component exact sequence as input. Kerz–Schmidt’s fibration hypothesis supplies one, as does smooth proper reciprocity in the proper case.

### [The inverse Artin map on Frobenius classes](Nyll/ClassFieldTheory/HigherDimensional/Mixed/ArithmeticComponents.lean#L69)

The inverse of the component isomorphism takes the arithmetic Frobenius of a closed point x to the component of the zero-cycle [x]. This gives an inverse on cycle classes without choosing a representative for the preimage.

X is integral, separated and of finite type over Spec ℤ, with a geometric base point. The formula takes an arithmetic reciprocity sequence as input, supplied in particular for regular X dominant over Spec ℤ.

### [Norm groups and complete splitting](Nyll/ClassFieldTheory/HigherDimensional/Mixed/ArithmeticSplitting.lean#L53)

A closed point x splits completely in a finite abelian cover precisely when the class of [x] belongs to the norm subgroup of that cover. In the Lean statement, every point above x must induce an isomorphism of residue fields.

X is regular, integral, separated and of finite type over Spec ℤ, with dominant structure morphism. The cover W → X is finite étale and Galois with abelian automorphism group.

## Tame and relative versions

### [Tame reciprocity over finite fields](Nyll/ClassFieldTheory/HigherDimensional/Wiesend/TameGeometric.lean#L85)

For the tame class group, norm subgroups from connected tame finite étale covers are exactly the subgroups of finite index. This is equivalent to having nonzero degree image. The degree-zero comparison is an isomorphism of finite groups.

X is a smooth, connected, separated scheme of finite type over a finite field. Choose a geometric base point. There is no fibration hypothesis in this tame version.

### [Tame reciprocity over the integers](Nyll/ClassFieldTheory/HigherDimensional/Mixed/TameArithmetic.lean#L107)

Reciprocity identifies the tame class group modulo the identity component with the tame abelian fundamental group. Both resulting groups are finite. The theorem also supplies the norm correspondence and the maximal abelian subcover.

X is connected, regular, flat, separated and of finite type over Spec ℤ. The relative map here is the structure morphism to Spec ℤ itself. A geometric base point fixes the fundamental group.

### [Relative reciprocity over a finite-field curve](Nyll/ClassFieldTheory/HigherDimensional/Wiesend/RelativeGeometric.lean#L29)

Impose the tame local conditions at the places with center on the base curve. An open subgroup of the relative class group comes from a norm precisely when it has finite index, or equivalently when its degree image is nonzero. The norm quotient is the Galois group of the maximal abelian subcover.

X is smooth, connected, separated and of finite type over a finite field k. The k-morphism X → R to a smooth k-curve is smooth on a nonempty open of X. Choose a geometric point of X.

### [Relative reciprocity over an arithmetic curve](Nyll/ClassFieldTheory/HigherDimensional/Mixed/TameArithmetic.lean#L92)

Relative reciprocity gives the exact sequence of topological groups and the open subgroup correspondence. Every connected relatively tame finite étale cover has a maximal abelian subcover realizing its norm quotient.

Let X be connected and regular, flat, separated and of finite type over Spec ℤ. Take a map to a connected regular separated scheme R of finite type over Spec ℤ of dimension at most one. The statement requires no smoothness assumption on the generic fiber.

## Kato–Saito reciprocity

### [Kato–Saito reciprocity for proper arithmetic schemes](Nyll/ClassFieldTheory/HigherDimensional/Mixed/KatoSaito.lean#L77)

The zero-cycle Artin map descends uniquely to an isomorphism of finite groups from CH₀(X) to the quotient of the abelianized fundamental group in which all real places split. Killing real inertia is part of the comparison.

X is connected and regular, proper and flat over Spec ℤ. Choose a geometric point. The Chow group uses ordinary rational equivalence.

### [Kato–Saito reciprocity for smooth proper varieties](Nyll/ClassFieldTheory/HigherDimensional/Wiesend/ProperReciprocity.lean#L115)

Closed-point Frobenius defines an injective map on CH₀(X) with dense image in the abelianized étale fundamental group. The subgroup of degree-zero cycles modulo rational equivalence is finite. Integral degree accounts for the restriction on the full image.

X is smooth, proper and integral over a finite field, in any dimension, with a geometric base point. The statement does not require a choice of fibration.

### [Relative Milnor K-cohomology on an arithmetic surface](Nyll/ClassFieldTheory/HigherDimensional/KatoSaito/SurfaceFundamental.lean#L78)

The Kato–Saito class group of the open surface, obtained by taking the limit of degree-two relative Milnor K-cohomology groups over boundary moduli, is topologically isomorphic to the full abelianized étale fundamental group. The inverse takes Frobenius classes to the corresponding interior cycles.

U is a regular integral open, dominant over Spec ℤ, in a normal integral proper arithmetic surface X of Krull dimension two. Every finite set of points of X lies in a common affine open. The function field of U contains a totally complex number field. The Lean statement records that X is Noetherian and Jacobson.

## Comparison with classical class groups

### [Classical idèles and zero-cycles on a proper curve](Nyll/ClassFieldTheory/HigherDimensional/Wiesend/ClassicalChow.lean#L46)

The idèle quotient that divides out the local units at the closed points of the proper curve is canonically isomorphic to CH₀ of the curve. The comparison retains the full integer degree. Both directions are available through the group equivalence.

Take a smooth proper integral curve over a finite field. The places are those of its function field corresponding to the closed points of the curve.

### [Arithmetic zero-cycles and the ideal class group](Nyll/ClassFieldTheory/HigherDimensional/Mixed/HorizontalChow.lean#L67)

On the full arithmetic curve of a number field, ordinary zero-cycle classes identify with the ideal class group of its ring of integers. Properness ensures that every finite place occurs in the comparison.

K is a number field. The integral scheme X comes with an open immersion into Spec $\mathcal O_K$ and a proper structure map to Spec ℤ. The target is the ordinary ideal class group.

## Classical reciprocity and existence

### Local fields

**[Finite abelian reciprocity](Nyll/ClassFieldTheory/Theorems/LocalClassFieldTheory/FiniteAbelianLocalReciprocity.lean)**. For each finite abelian extension L/K, a continuous surjective Artin map Kˣ → Gal(L/K) has kernel N(Lˣ).

**[Existence and classification](Nyll/ClassFieldTheory/Theorems/LocalClassFieldTheory/FiniteAbelianLocalExistenceOrderIso.lean)**. Finite abelian extensions in a fixed separable closure correspond, with reversed inclusion, to open finite-index subgroups of Kˣ via norms.

### Number fields

**[Finite abelian reciprocity](Nyll/ClassFieldTheory/Theorems/GlobalClassFieldTheory/FiniteAbelianGlobalReciprocity.lean)**. Each finite abelian extension L/K admits a modulus and a surjective ray-class Artin map to Gal(L/K), sending prime classes away from the modulus to arithmetic Frobenius.

**[Class-field existence](Nyll/ClassFieldTheory/Theorems/ConductorsAndRayClassFields/RayClassSubgroupExistence.lean)**. Every subgroup of a ray class group is the kernel of the Frobenius-normalized Artin map of a finite abelian extension.

### Global function fields

**[Finite abelian reciprocity](Nyll/ClassFieldTheory/Theorems/FunctionField/FiniteReciprocity.lean)**. For each finite abelian extension L/K, the Artin map identifies $C_K/N(C_L)$ with Gal(L/K), where C denotes the idèle class group.

**[Class-field existence and uniqueness](Nyll/ClassFieldTheory/Theorems/FunctionField/ClassField.lean)**. Every open finite-index subgroup of C_K in its usual topology is the norm subgroup of a unique finite abelian extension in a fixed separable closure.

[Higher-dimensional entry point](Nyll/ClassFieldTheory/HigherDimensional.lean) · [Kerz–Schmidt paper index](Nyll/Papers/KerzSchmidt09HigherDimensionalClassFieldTheory.lean)

## Use this library

The [toolchain](lean-toolchain) selects **Lean 4.37.0**. The
[manifest](lake-manifest.json) pins [Mathlib](https://github.com/leanprover-community/mathlib4/tree/b19a33db3379b26e9dd8e640ee93c4f0548fca0a) at `b19a33db3379` and [Stacks](https://github.com/n-yamaguchi-0729/Stacks/tree/eb0a4de82637b391b4d9847df34c25de628507db) at `eb0a4de82637`.
Use one `Nyll` dependency per project. To combine distributions, use
[NYLL](https://github.com/n-yamaguchi-0729/NYLL) instead.

Add this block to the consuming project's `lakefile.toml`.

```toml
[[require]]
name = "Nyll"
git = "https://github.com/n-yamaguchi-0729/ClassFieldTheory.git"
rev = "main"
```

Run `lake update Nyll` in the consuming project and commit its generated
`lake-manifest.json` to keep the resolved revisions. For the entire
distribution use `import Nyll`. For a narrower import, choose the line
you need from these examples.

```lean
import Nyll.ClassFieldTheory.All
import Nyll.Papers.KerzSchmidt09HigherDimensionalClassFieldTheory
```

## Build and verification

Run these commands from the root of a checkout with the committed manifest.

```sh
lake exe cache get
lake --wfail build +Nyll
```

The first command fetches Mathlib’s cache. The second builds the `Nyll`
entry point and its imports with warnings treated as failures. This edition
contains **7,390 Lean source files** and depends on **18,431 Stacks modules**
through direct and transitive imports. These are source counts.

For verification, check the Lean build, the declaration audit, NanoDa and
Lean kernel replay in the [workflow](https://github.com/n-yamaguchi-0729/ClassFieldTheory/actions/workflows/lean.yml).
Inspect the run for the exact commit and the outcome of each stage.
The Lean declarations specify the statements and assumptions.
Their mathematical interpretation requires separate review.

## Authorship and license

[Naganori Yamaguchi](https://github.com/n-yamaguchi-0729) sets the mathematical goals and scope, directs development and maintains NYLL. OpenAI Codex wrote the original NYLL code under his direction.

<!-- nyll-publication:credits:begin -->
Original NYLL code and documentation are copyright © 2026 Naganori Yamaguchi and released under the [Apache License 2.0](LICENSE), except where a file specifies otherwise. See [NOTICE](NOTICE) for third-party credits. Upstream authors retain their rights. An absent copyright notice does not transfer ownership to NYLL.

The source history includes work from [Anthropic’s Fermat’s Last Theorem project](https://github.com/anthropics/fermats-last-theorem), earlier FLT contributors and Mathlib. The source maps in this distribution preserve the upstream notices and earlier attributions.

[pi1 attribution](Nyll/EtaleFundamentalGroups/Pi1/ATTRIBUTION.md) · [License](Nyll/EtaleFundamentalGroups/Pi1/LICENSE) · [Historical source manifest](Nyll/EtaleFundamentalGroups/Pi1/UPSTREAM.json)
<!-- nyll-publication:credits:end -->
