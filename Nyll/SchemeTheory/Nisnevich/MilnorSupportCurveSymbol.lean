/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCurveModulus
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRelativeComponent
public import Nyll.SchemeTheory.Nisnevich.MilnorPrincipalUnits

/-! # Relative differential for a prescribed family of local moduli -/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} [IsIntegral X] [IsNormal X] [IsNoetherian X]
    (hd : height (genericPoint X) = 1) {ι : Type*} [Finite ι]
    (p : ι → closedPoints X) (hp : Function.Injective p) (e : ι → ℕ) {d : ℕ}

local notation "J" => branchModulus p e
local notation "hJ" => branchModulus_avoids_generic p e hd

include hp in
theorem branchModulus_differential_eq_zero_iff (hn : 0 < d) (a : K X.functionField d) (i : ι) :
    curveRelativeDifferential hd (hJ) d a (p i) = 0 ↔
      a ∈ fractionCongruence X.functionField
        (maximalIdeal (X.presheaf.stalk (p i).val) ^ e i) d := by
  rw [← branchModulus_stalk_at p hp e, ← curveRelativeComponent_ker hd (J) (hJ) (p i) hn]
  rfl

include hp in
theorem branchModulus_one_iff (a : K X.functionField 1) :
    (∀ i, curveRelativeDifferential hd (hJ) 1 a (p i) = 0) ↔
      ∀ i, (unitsEquiv X.functionField a).toMul ∈
        DVR.principal X.functionField (maximalIdeal (X.presheaf.stalk (p i).val) ^ e i) := by
  exact forall_congr' fun i =>
    (branchModulus_differential_eq_zero_iff hd p hp e zero_lt_one a i).trans
      (mem_fractionCongruence_one_iff _ _ _)

theorem branchModulus_differential_off (z : closedPoints X)
    (hz : z.val ∉ Set.range (fun i => (p i).val)) (n : ℕ) (a : K X.functionField (n + 1)) :
    let := dvr_closedPoint hd z
    let hs := ((J).stalkIdeal_eq_top_iff).mp (branchModulus_stalk_off p e z.val hz)
    relativeInteriorEquiv hd (J) z hs n (curveRelativeDifferential hd (hJ) (n + 1) a z) =
      stalkResidue z.val n a :=
  relativeInteriorEquiv_curveRelativeDifferential hd (J) (hJ) z _ n a

include hp in
theorem exists_modulus_with_branch_conditions
    (I : ∀ i, Ideal (X.presheaf.stalk (p i).val)) (hI : ∀ i, I i ≠ ⊥) :
    ∃ M : X.IdealSheafData, ∃ h : genericPoint X ∉ M.support,
      (∀ z : X, z ∉ Set.range (fun i => (p i).val) → M.stalkIdeal z = ⊤) ∧
      ∀ n : ℕ, 0 < n → ∀ (a : K X.functionField n) (i : ι),
        curveRelativeDifferential hd h n a (p i) = 0 ↔
          a ∈ fractionCongruence X.functionField (I i) n := by
  obtain ⟨M, h, hm, hz⟩ := exists_branchModulus_of_local_ideals p hp hd I hI
  refine ⟨M, h, hz, fun n hn a i => ?_⟩
  rw [← hm i, ← curveRelativeComponent_ker hd M h (p i) hn]
  rfl

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
