/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ProperBoundary
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.RealLifting
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.RealSymbol
public import Nyll.EtaleFundamentalGroups.GeometricFiber.RealInertia
import Nyll.ClassFieldTheory.HigherDimensional.PointedQuotient
import Nyll.ProCGroups.ProC.Quotients.ClosedNormal
import Nyll.ProCGroups.Abelian.ClosedTests

/-! # Reciprocity carries the proper boundary to inertia at real points -/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open CategoryTheory.PreGaloisCategory AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

attribute [local instance] IsAlgClosed.ulift

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [IsProper p] (z : Spec (.of Ω) ⟶ X)

local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "B" => Additive G
local notation "ρ" => reciprocity p z

section Horizontal

variable {T : Scheme.{u}} [IsIntegral T] (K : Type u) [Field K] [NumberField K]
    (j : T ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (i : T ⟶ X) [IsFinite i]

local notation "U" => Arithmetic.places K (Set.range j)
local notation "C" => Arithmetic.Classes K U

/-- Compatibility on a horizontal model at an arbitrary real point. -/
theorem horizontal_realSymbol (x : Spec (.of (ULift.{u} ℂ)) ⟶ T)
    (hx : IsRealPoint x) (a : C)
    (ha : Arithmetic.curveReciprocity K j x a = realSymbol hx x) :
    ρ (fromTest p (.horizontal K j) i (Additive.ofMul a)) =
      Additive.ofMul (realSymbol (hx.comp i) z) := by
  let r := i ≫ p
  let b := (horizontalEquiv K j r).symm (Additive.ofMul a)
  have hb : push r p i b = fromTest p (.horizontal K j) i (Additive.ofMul a) := by
    let m := CurveModel.horizontal K j
    let c : m.Group := Additive.ofMul a
    have he : push r p i ((curveEquiv r m).symm c) = fromTest p m i c := by
      rw [curveEquiv_symm r m c, push_fromTest]
      congr 1
    exact he
  apply Additive.toMul.injective
  rw [← hb, ← reciprocity_push r p i x z b]
  have hr : (reciprocity r x b).toMul = realSymbol hx x :=
    (horizontalEquiv_symm_reciprocity K j r x a).trans ha
  rw [hr, realSymbol_self, realSymbol_map]
  rfl

theorem horizontal_boundary_le_iff (H : AddSubgroup B) (ho : IsOpen (H : Set B)) :
    (CurveModel.horizontal K j).boundary ≤
      (H.comap ρ).comap (fromTest p (.horizontal K j) i) ↔
    ∀ (x : Spec (.of (ULift.{u} ℂ)) ⟶ T) (hx : IsRealPoint x),
      Additive.ofMul (realSymbol (hx.comp i) z) ∈ H := by
  have := surjective_numberRing_of_proper K j (i ≫ p)
  let D : AddSubgroup (Additive C) := (H.comap ρ).comap (fromTest p (.horizontal K j) i)
  let N : Subgroup C := D.toSubgroup'
  have hn : IsOpen (N : Set C) :=
    (ho.preimage (continuous_reciprocity p z)).preimage
      (continuous_fromTest p (.horizontal K j) i)
  change Arithmetic.boundaryClasses K U ≤ N ↔ _
  rw [Arithmetic.boundaryClasses_le_iff_realSymbol K j N hn]
  constructor
  · intro h x hx
    obtain ⟨a, ha⟩ := Arithmetic.curveReciprocity_surjective K j x (realSymbol hx x)
    rw [← horizontal_realSymbol p z K j i x hx a ha]
    exact h x hx a ha
  · intro h x hx a ha
    change ρ (fromTest p (.horizontal K j) i (Additive.ofMul a)) ∈ H
    rw [horizontal_realSymbol p z K j i x hx a ha]
    exact h x hx

end Horizontal

/-- Open tests of the boundary are exactly open tests of real inertia.
In particular this identification does not require regularity. -/
theorem boundary_map_le_iff (H : AddSubgroup B) (ho : IsOpen (H : Set B)) :
    (boundary p).map ρ ≤ H ↔ realInertia z ≤ H := by
  let e := AddMonoidHom.id B
  have : CompactSpace B := inferInstanceAs (CompactSpace G)
  have hd : DenseRange e := Function.surjective_id.denseRange
  have hc : Corresponds e H := corresponds_of_dense _ _ hd ⟨⟨H, ho⟩, rfl⟩
  obtain ⟨V, hV, ha, he, _⟩ := exists_pointed_deck_quotient z e H continuous_id hd hc
  have := connectedSpace_left_of_isConnected V
  let y := V.left.algClosedPointHom (Classical.arbitrary V.left)
  have he' : H = (abelianFundamentalGroupHom (Y := X) y V.hom z).toMonoidHom.range.toAddSubgroup :=
    AddSubgroup.ext (he y)
  rw [AddSubgroup.map_le_iff_le_comap, boundary_le_iff, he', realInertia_le_iff_splits,
    splitsAtRealPoints_iff_horizontal p (show V.left ⟶ X from V.hom)]
  constructor
  · intro h T hT K k hK j hj i hi x hx
    refine (realSymbol_mem_iff (hx.comp i) z V y).mp ?_
    exact (horizontal_boundary_le_iff p z K j i _ (he' ▸ ho)).mp (h K j i) x hx
  · intro h T hT K k hK j hj i hi
    apply (horizontal_boundary_le_iff p z K j i _ (he' ▸ ho)).mpr
    intro x hx
    exact (realSymbol_mem_iff (hx.comp i) z V y).mpr (h K j i x hx)

/-- Before using the class field theorem, one already obtains equality
after taking the closure of the image. -/
theorem boundary_map_closure : ((boundary p).map ρ).topologicalClosure = realInertia z := by
  have : TotallyDisconnectedSpace G :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)
  have : TotallyDisconnectedSpace B := inferInstanceAs (TotallyDisconnectedSpace G)
  have := nonarchimedean_of_totallyDisconnected B
  exact topologicalClosure_eq_of_open_tests _ _ (isClosed_realInertia z)
    (boundary_map_le_iff p z)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
