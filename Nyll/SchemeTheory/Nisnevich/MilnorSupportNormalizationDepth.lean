/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportFiberDepth
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceBoundaryFinite
public import Nyll.SchemeTheory.Divisors.PointIdealStalk

/-! # A single power of a modulus for a finite normalization

Every boundary point of the original curve is covered by the same
power of the pulled-back modulus. The weight-one congruence subgroups
on the two function fields are cofinal under the birational map.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian X]
    [IsLocallyNoetherian Y] [IsNormal Y]
    (hdX : height (genericPoint X) = 1) (hdY : height (genericPoint Y) = 1)
    (f : Y ⟶ X) [IsFinite f] (hf : DenseRange f) (hb : IsBirational f)
    (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support)

local notation "J" => I.comap f
local notation "g" => Units.map (RingHom.toMonoidHom (f.denseFieldMap hf))
local notation "Kf" => RingMilnor.map (f.denseFieldMap hf)

include hdX hdY hb hi in
theorem exists_normalization_symbol_depth (d : ℕ) :
    ∃ N : ℕ, ∀ (x : Boundary I) (a : Fin d → X.functionFieldˣ) (i : Fin d),
      (∀ y : closedPoints Y, f y.val = x.val.val →
        g (a i) ∈ DVR.principal Y.functionField (((J) ^ (N + 1)).stalkIdeal y.val)) →
      symbol a ∈ fractionCongruence X.functionField (I.stalkIdeal x.val.val) d := by
  have := boundary_finite hdX I hi
  choose n _ hn using fun x : Boundary I =>
    exists_fiber_symbol_depth hdX hdY f hf hb x.val (I.stalkIdeal x.val.val)
      (stalkIdeal_ne_bot_of_generic I hi _) (stalkIdeal_ne_top_of_mem I _ x.property) d
  obtain ⟨N, hN⟩ := (Set.finite_range n).bddAbove
  refine ⟨N, fun x a i ha => hn x a i fun y => ?_⟩
  have hy : y.val.val ∈ (J).support := by
    rw [IdealSheafData.support_comap]
    exact (show f y.val.val ∈ I.support from y.property.symm ▸ x.property)
  refine DVR.principal_mono Y.functionField ?_ (ha y.val y.property)
  rw [IdealSheafData.stalkIdeal_pow]
  exact (Ideal.pow_le_pow_right ((hN (Set.mem_range_self x)).trans N.le_succ)).trans
    (pow_le_pow_left (le_maximalIdeal (stalkIdeal_ne_top_of_mem (J) _ hy)) _)

include hdX hdY hb hi in
theorem exists_normalization_boundary_depth :
    ∃ N : ℕ, ((boundaryDiagonal ((J) ^ (N + 1)) 0).ker).comap (Kf 1) ≤
      (boundaryDiagonal I 0).ker := by
  obtain ⟨N, hN⟩ := exists_normalization_symbol_depth hdX hdY f hf hb I hi 1
  refine ⟨N, fun a ha => ?_⟩
  obtain ⟨u, rfl⟩ := (unitsEquiv X.functionField).symm.surjective a
  change Kf 1 (symbol (fun _ => u.toMul)) ∈ (boundaryDiagonal ((J) ^ (N + 1)) 0).ker at ha
  rw [map_symbol, mem_boundaryDiagonal_ker_iff] at ha
  apply (mem_boundaryDiagonal_ker_iff I 0 _).mpr
  intro x
  apply hN x (fun _ => u.toMul) 0
  intro y hy
  have hm : y.val ∈ ((J) ^ (N + 1)).support := by
    rw [IdealSheafData.support_pow_succ, IdealSheafData.support_comap]
    exact (show f y.val ∈ I.support from hy.symm ▸ x.property)
  have e := (mem_fractionCongruence_one_iff _ Y.functionField _).mp (ha ⟨y, hm⟩)
  change (toUnits (symbol (g ∘ fun _ : Fin 1 => u.toMul))).toMul ∈ _ at e
  rw [toUnits_symbol] at e
  exact e

omit [IsNoetherian X] [IsLocallyNoetherian Y] [IsNormal Y] in
theorem boundaryDiagonal_ker_pullback (n : ℕ) :
    (boundaryDiagonal I n).ker ≤ (boundaryDiagonal (J) n).ker.comap (Kf (n + 1)) := by
  intro a ha
  apply (mem_boundaryDiagonal_ker_iff (J) n _).mpr
  intro y
  have hx : f y.val.val ∈ closedPoints X := by
    apply mem_closedPoints_iff.mpr
    simpa only [Set.image_singleton] using
      f.isClosedMap _ (mem_closedPoints_iff.mp y.val.property)
  have hm : f y.val.val ∈ I.support := by
    have h (z : Y) : z ∈ (J).support → f z ∈ I.support := by
      rw [IdealSheafData.support_comap]
      exact id
    exact h _ y.property
  exact map_mem_stalkCongruence I f hf y.val.val a
    ((mem_boundaryDiagonal_ker_iff I n a).mp ha ⟨⟨_, hx⟩, hm⟩)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
