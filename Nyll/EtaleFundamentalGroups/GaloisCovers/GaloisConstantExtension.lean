/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.FieldCoverQuotient
public import Nyll.EtaleFundamentalGroups.GeometricFiber.DeckNorm
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Deck groups of connected constant field extensions -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

variable {k : Type u} [Field k] {X : Scheme.{u}} [ConnectedSpace X]
    (c : X ⟶ Spec (.of k)) (K : Type u) [Field K] [Algebra k K]
    [FiniteDimensional k K] [_root_.IsGalois k K]

local notation "Y" => Limits.pullback c (ξ k K)
local notation "p" => Limits.pullback.fst c (ξ k K)

/-- If a finite Galois extension of constants leaves the scheme connected,
the resulting cover is Galois with deck group of the original order. -/
theorem isGalois_and_natCard_aut_constantCover [ConnectedSpace ↥(Y : Scheme.{u})] :
    IsGalois (mk p) ∧ Nat.card (Aut (mk p)) = Module.finrank k K := by
  let t : ↥(Y : Scheme.{u}) := Classical.choice inferInstance
  let Ω := AlgebraicClosure ((Y).residueField t)
  let y := ξ ((Y).residueField t) Ω ≫ (Y).fromSpecResidueField t
  have hW : IsGalois (mk p) := isGalois_mk_pullback_fst c (ξ k K)
    (EtaleFundamentalGroups.fieldFiniteEtaleCover_isGalois k K) y
  refine ⟨hW, ?_⟩
  rw [(isGalois_iff_card_aut_eq_finrank (y ≫ p) (mk p)).mp hW]
  change (p).finrank ((y ≫ p) (IsLocalRing.closedPoint Ω)) = _
  rw [Scheme.Hom.finrank_pullback_fst]
  exact (Scheme.Hom.finrank_SpecMap_algebraMap k K _).trans
    (by rw [Module.rankAtStalk_eq_finrank_of_free]; rfl)

end AlgebraicGeometry.FiniteEtale
