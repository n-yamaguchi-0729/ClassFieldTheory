/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.LiftCriterion
public import Nyll.SchemeTheory.Morphisms.ResidueFibre
public import Nyll.SchemeTheory.Cycles.Zero.Pushforward
public import Nyll.SchemeTheory.Morphisms.ClosedPointPreimage

/-! # Closed points below a geometric fibre -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [JacobsonSpace X] (W : FiniteEtale X)
    (x : closedPoints X)

/-- The closed points above the specified closed point. -/
abbrev closedFibre := {y : closedPoints W.left // Scheme.Hom.onClosedPoints (Y := X) W.hom y = x}

local notation "F" => X.residueField x.val
local notation "α" => X.fromSpecResidueField x.val
local notation "κ" Ω:max => Spec.map (CommRingCat.ofHom (algebraMap F Ω))

variable (Ω : Type u) [Field Ω] [IsAlgClosed Ω] [Algebra (X.residueField x.val) Ω]

/-- Forget the embedding of the finite residue extension. -/
def closedFibrePoint (a : (fiber (κ Ω ≫ α)).obj W) : closedFibre W x := by
  let g := fiberObjEquivHom (κ Ω ≫ α) W a
  let y := g.left (IsLocalRing.closedPoint Ω)
  let f : W.left ⟶ X := W.hom
  have he : f y = x.val :=
    (congrArg (fun i : Spec (.of Ω) ⟶ X ↦ i (IsLocalRing.closedPoint Ω))
      (show g.left ≫ f = κ Ω ≫ α from g.w)).trans
        (X.fromSpecResidueField_apply x.val ((κ Ω) (IsLocalRing.closedPoint Ω)))
  have hc : f y ∈ closedPoints X := he.symm ▸ x.property
  exact ⟨⟨y, f.preimage_closedPoints_subset_closedPoints hc⟩, Subtype.ext he⟩

theorem closedFibrePoint_surjective
    (hfin : ∀ y : closedPoints W.left, Finite (W.left.residueField y.val)) :
    Function.Surjective (closedFibrePoint W x Ω) := by
  intro y
  have := hfin y.val
  let f : W.left ⟶ X := W.hom
  have he : f y.val.val = x.val := congrArg Subtype.val y.property
  obtain ⟨b, hb, hb'⟩ := f.exists_geometric_lift y.val.val he Ω
  let a := (fiberObjEquivHom (κ Ω ≫ α) W).symm (Over.homMk b hb')
  have ha : (fiberObjEquivHom (κ Ω ≫ α) W a).left = b := by
    unfold a
    rw [Equiv.apply_symm_apply]
    rfl
  refine ⟨a, Subtype.ext (Subtype.ext ?_)⟩
  exact (congrArg (fun i : Spec (.of Ω) ⟶ W.left ↦ i (IsLocalRing.closedPoint Ω)) ha).trans hb

omit [JacobsonSpace X] in
/-- On a Galois cover one rational lift provides rational lifts at every
geometric point over the same base point. -/
theorem exists_deck_lift [ConnectedSpace X] [IsGalois W] (b : Spec F ⟶ W.left) (hb : b ≫ W.hom = α)
    (a : (fiber (κ Ω ≫ α)).obj W) :
    ∃ c : Spec F ⟶ W.left, κ Ω ≫ c = (fiberObjEquivHom (κ Ω ≫ α) W a).left := by
  let z := κ Ω ≫ α
  let t := (fiberObjEquivHom z W).symm (Over.homMk (κ Ω ≫ b) (by rw [Category.assoc, hb]; rfl))
  obtain ⟨σ, hσ⟩ := (evaluation_aut_bijective_of_isGalois (fiber z) W t).surjective a
  change (fiber z).map σ.asIso.hom t = a at hσ
  refine ⟨b ≫ σ.asIso.hom.left, ?_⟩
  rw [← hσ, ← fiberObjEquivHom_naturality, ← Category.assoc]
  have ht : (fiberObjEquivHom z W t).left = κ Ω ≫ b := by
    unfold t
    rw [Equiv.apply_symm_apply]
    rfl
  exact congrArg (· ≫ σ.asIso.hom.left) ht.symm

end AlgebraicGeometry.FiniteEtale
