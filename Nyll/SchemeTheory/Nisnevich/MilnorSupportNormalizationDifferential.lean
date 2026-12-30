/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportNormalizationDepth
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportSingularComponent

/-! # Descent of the relative boundary differential

For a singular source the symbol conditions suffice to kill all its
boundary classes. On a normal curve they are also necessary. A single
power of the pulled-back modulus therefore suffices for descent of
boundary vanishing along any finite normalization in weight one.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

attribute [local instance] smallNisnevichGrothendieck

open TopologicalSpace RingMilnor Order

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y] [IsNoetherian X]
    [IsNoetherian Y] [IsNormal Y]
    (hdX : height (genericPoint X) = 1) (hdY : height (genericPoint Y) = 1)
    (f : Y ⟶ X) [IsFinite f] (hf : DenseRange f) (hb : IsBirational f)
    (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support)

local notation "J" => I.comap f
local notation "hJ" => comap_avoids_generic I f hf hi
local notation "Kf" => RingMilnor.map (f.denseFieldMap hf)

theorem differential_eq_zero_of_mem_boundaryDiagonal_ker (n : ℕ)
    (a : K X.functionField (n + 1)) (ha : a ∈ (boundaryDiagonal I n).ker) (x : Boundary I) :
    curveRelativeDifferential hdX hi (n + 1) a x.val = 0 :=
  AddMonoidHom.mem_ker.mp (fractionCongruence_le_curveRelativeComponent_ker
    hdX I hi x.val _ ((mem_boundaryDiagonal_ker_iff I n a).mp ha x))

theorem differential_eq_zero_iff_mem_boundaryDiagonal_ker [IsNormal X] (n : ℕ)
    (a : K X.functionField (n + 1)) :
    (∀ x : Boundary I, curveRelativeDifferential hdX hi (n + 1) a x.val = 0) ↔
      a ∈ (boundaryDiagonal I n).ker := by
  refine ⟨fun h => ?_, fun ha => differential_eq_zero_of_mem_boundaryDiagonal_ker hdX I hi n a ha⟩
  apply (mem_boundaryDiagonal_ker_iff I n a).mpr
  intro x
  rw [← curveRelativeComponent_ker hdX I hi x.val (Nat.succ_pos n)]
  exact h x

include hb in
theorem exists_normalization_differential_depth :
    ∃ N : ℕ, ∀ a : K X.functionField 1,
      (∀ y : Boundary ((J) ^ (N + 1)),
        curveRelativeDifferential hdY (I := (J) ^ (N + 1)) (hJ) 1 (Kf 1 a) y.val = 0) →
      ∀ x : Boundary I, curveRelativeDifferential hdX hi 1 a x.val = 0 := by
  obtain ⟨N, hN⟩ := exists_normalization_boundary_depth hdX hdY f hf hb I hi
  refine ⟨N, fun a ha => differential_eq_zero_of_mem_boundaryDiagonal_ker hdX I hi 0 a ?_⟩
  exact hN ((differential_eq_zero_iff_mem_boundaryDiagonal_ker hdY
    ((J) ^ (N + 1)) (hJ) 0 (Kf 1 a)).mp ha)

omit [IsNoetherian X] [IsNormal Y] in
theorem differential_pullback_of_mem_boundaryDiagonal_ker (n : ℕ)
    (a : K X.functionField (n + 1)) (ha : a ∈ (boundaryDiagonal I n).ker) :
    ∀ y : Boundary (J), curveRelativeDifferential hdY (hJ) (n + 1) (Kf (n + 1) a) y.val = 0 :=
  differential_eq_zero_of_mem_boundaryDiagonal_ker hdY (J) (hJ) n (Kf (n + 1) a)
    (boundaryDiagonal_ker_pullback f hf I n ha)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
