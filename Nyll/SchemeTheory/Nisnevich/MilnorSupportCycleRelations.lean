/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCycle
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportNormalizationDifferential

/-! # Principal cycle relations and normalization

For a modulus on a singular curve use its own local congruence groups
and the orders defined by lengths. Passing to a finite normalization
enlarges the subgroup of relations. A single higher power of the
pulled-back modulus brings its pushforward back inside that subgroup.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] (I : X.IdealSheafData)

/-- Principal cycles with the prescribed congruences at all boundary points. -/
def curvePrincipalRelations : AddSubgroup (ZeroCycle X) :=
  (boundaryDiagonal I 0).ker.map (milnorOrderCycle X)

theorem mem_curvePrincipalRelations_iff (z : ZeroCycle X) :
    z ∈ curvePrincipalRelations I ↔ ∃ a : X.functionFieldˣ,
      (∀ x : Boundary I, a ∈ DVR.principal X.functionField (I.stalkIdeal x.val.val)) ∧
      ∀ x : closedPoints X, z x = X.ord a x.val := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨(unitsEquiv X.functionField a).toMul, fun x =>
      (mem_fractionCongruence_one_iff _ _ _).mp ((mem_boundaryDiagonal_ker_iff I 0 a).mp ha x),
      fun x => milnorOrderCycle_apply X a x⟩
  rintro ⟨a, ha, hz⟩
  obtain ⟨t, ht⟩ := (unitsEquiv X.functionField).surjective (Additive.ofMul a)
  refine ⟨t, (mem_boundaryDiagonal_ker_iff I 0 t).mpr fun x => ?_, Finsupp.ext fun x => ?_⟩
  · rw [mem_fractionCongruence_one_iff, ht]
    exact ha x
  rw [milnorOrderCycle_apply, ht]
  exact (hz x).symm

theorem curvePrincipalRelations_boundary {z : ZeroCycle X} (hz : z ∈ curvePrincipalRelations I)
    (x : closedPoints X) (hx : x.val ∈ I.support) : z x = 0 := by
  obtain ⟨a, ha, rfl⟩ := hz
  exact stalkCongruence_le_milnorOrder_ker I x.val
    ((mem_boundaryDiagonal_ker_iff I 0 a).mp ha ⟨x, hx⟩)

variable {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y] [JacobsonSpace X]
    (hdX : height (genericPoint X) = 1) (hdY : height (genericPoint Y) = 1)
    (f : Y ⟶ X) [IsFinite f] (hb : IsBirational f)

local notation "J" => I.comap f

include hdX hdY hb in
theorem curvePrincipalRelations_le_push :
    curvePrincipalRelations I ≤ (curvePrincipalRelations (J)).map (ZeroCycle.push f) := by
  have hf : DenseRange f := hb.isDominant.denseRange
  rintro _ ⟨a, ha, rfl⟩
  exact ⟨milnorOrderCycle Y (RingMilnor.map (f.denseFieldMap hf) 1 a),
    ⟨_, boundaryDiagonal_ker_pullback f hf I 0 ha, rfl⟩,
    push_milnorOrderCycle f hdX hdY hf hb a⟩

include hdX hdY hb in
theorem exists_push_curvePrincipalRelations_le [IsNormal Y] (hi : genericPoint X ∉ I.support) :
    ∃ N : ℕ, (curvePrincipalRelations ((J) ^ (N + 1))).map (ZeroCycle.push f) ≤
      curvePrincipalRelations I := by
  have hf : DenseRange f := hb.isDominant.denseRange
  obtain ⟨N, hN⟩ := exists_normalization_boundary_depth hdX hdY f hf hb I hi
  refine ⟨N, ?_⟩
  rintro _ ⟨_, ⟨b, hb', rfl⟩, rfl⟩
  obtain ⟨a, rfl⟩ := (map_bijective 1 (f.denseFieldMap hf)
    (denseFieldMap_bijective_of_birational f hf hb)).surjective b
  exact ⟨a, hN hb', (push_milnorOrderCycle f hdX hdY hf hb a).symm⟩

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
