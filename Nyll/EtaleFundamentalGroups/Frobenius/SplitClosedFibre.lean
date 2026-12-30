/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.ClosedFibre

/-! # Residue cardinalities above split and nonsplit points -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [JacobsonSpace X] (W : FiniteEtale X)
    (x : closedPoints X)

local notation "F" => X.residueField x.val
local notation "α" => X.fromSpecResidueField x.val
local notation "κ" Ω:max => Spec.map (CommRingCat.ofHom (algebraMap F Ω))

variable {L : Type u} [Field L] [IsSepClosed L] (z : Spec (.of L) ⟶ X)

variable [ConnectedSpace X] [IsGalois W]
    (hfin : ∀ y : closedPoints W.left, Finite (W.left.residueField y.val))

private theorem card_source {K : Type u} [Field K] [Finite K] {Y : Scheme.{u}}
    (c : Spec (.of K) ⟶ Y) :
    Nat.card (Y.residueField (c (IsLocalRing.closedPoint K))) ≤ Nat.card K :=
  Nat.card_le_card_of_injective _
    (Y.descResidueField (Scheme.stalkClosedPointTo c)).hom.injective

include hfin

omit [IsGalois W] in
/-- The geometric degree bounds the number of closed points above any point. -/
theorem closedFibre_bound : Finite (closedFibre W x) ∧
    Nat.card (closedFibre W x) ≤ Nat.card ((fiber z).obj W) := by
  let Ω := AlgebraicClosure (X.residueField x.val)
  have h := closedFibrePoint_surjective W x Ω hfin
  obtain ⟨s⟩ := nonempty_fiber_iso (κ Ω ≫ α) z
  exact ⟨Finite.of_surjective _ h, (Nat.card_le_card_of_surjective _ h).trans_eq
    (Nat.card_congr (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso (s.app W).hom)))⟩

/-- A single rational lift forces equality at every residue field and
equality of geometric degree and the number of points. -/
theorem split_closedFibre [Finite (X.residueField x.val)] (b : Spec F ⟶ W.left)
    (hb : b ≫ W.hom = α) :
    Nat.card (closedFibre W x) = Nat.card ((fiber z).obj W) ∧
    ∀ y : closedFibre W x, Nat.card (W.left.residueField y.val.val) = Nat.card F := by
  let Ω := AlgebraicClosure (X.residueField x.val)
  let w := κ Ω ≫ α
  let f : W.left ⟶ X := W.hom
  let r := closedFibrePoint W x Ω
  have h := closedFibrePoint_surjective W x Ω hfin
  have hcard (a : (fiber w).obj W) :
      Nat.card (W.left.residueField (r a).val.val) = Nat.card F := by
    have := hfin (r a).val
    have he : f (r a).val.val = x.val := congrArg Subtype.val (r a).property
    refine le_antisymm ?_ ?_
    · obtain ⟨c, hc⟩ := exists_deck_lift W x Ω b hb a
      have he' : (r a).val.val = c (IsLocalRing.closedPoint F) := by
        change (fiberObjEquivHom w W a).left (IsLocalRing.closedPoint Ω) = _
        rw [← hc]
        exact congrArg c (Subsingleton.elim _ _)
      rw [he']
      exact card_source (K := F) c
    · rw [← he]
      exact Nat.card_le_card_of_injective _ (f.residueFieldMap _).hom.injective
  have hi : Function.Injective r := by
    intro a c he
    let v := fiberObjEquivHom w W
    have h₀ : f (r a).val.val = x.val := congrArg Subtype.val (r a).property
    have := hfin (r a).val
    have hι : IsIso (f.residueFieldMap (r a).val.val) := f.isIso_residue_of_card (by
      rw [h₀, hcard])
    have : IsIso (f.residueFieldMap ((v a).left (IsLocalRing.closedPoint Ω))) := hι
    apply v.injective
    apply Over.OverMorphism.ext
    exact f.eq_of_lifts (v a).left (v c).left
      (congrArg (fun t : closedFibre W x ↦ t.val.val) he) ((v a).w.trans (v c).w.symm)
  obtain ⟨s⟩ := nonempty_fiber_iso w z
  refine ⟨(Nat.card_congr (Equiv.ofBijective _ ⟨hi, h⟩)).symm.trans
    (Nat.card_congr (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso (s.app W).hom))),
    fun y ↦ ?_⟩
  obtain ⟨a, rfl⟩ := h y
  exact hcard a

omit [ConnectedSpace X] [IsGalois W] in
/-- If there is no rational lift, all residue cardinalities grow at
least quadratically. -/
theorem nonsplit_closedFibre (h : ¬ ∃ b : Spec F ⟶ W.left, b ≫ W.hom = α)
    (y : closedFibre W x) : Nat.card F ^ 2 ≤ Nat.card (W.left.residueField y.val.val) := by
  have := hfin y.val
  let f : W.left ⟶ X := W.hom
  have he : f y.val.val = x.val := congrArg Subtype.val y.property
  rw [← he]
  apply f.card_residue_ge_sq
  rw [he]
  exact h

end AlgebraicGeometry.FiniteEtale
