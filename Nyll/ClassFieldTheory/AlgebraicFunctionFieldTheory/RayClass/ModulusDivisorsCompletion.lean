/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ModulusDivisorsLocal
public import Mathlib.Topology.Algebra.Group.Quotient
import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianApproximation

/-! # Local divisor groups and completion

The residue field need not be finite. Openness of the congruence
subgroup at a single place follows directly from the valuation topology.
Density then gives a representative in the global field for every
completed local class.
-/

@[expose] public section

noncomputable section

open AlgebraicCurve
open scoped WithZero

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K]
    (m : Modulus k K) (v : Place k K)

/-- The higher units are open at every place, also for infinite constant fields. -/
theorem isOpen_placeHigherUnits (n : ℕ) :
    IsOpen (localHigherUnitGroup v n : Set v.adicCompletionˣ) := by
  refine Subgroup.isOpen_mono (localHigherUnitGroup_antitone v (Nat.le_succ n)) ?_
  let w := (Valued.v : Valuation v.adicCompletion ℤᵐ⁰)
  obtain ⟨r, hr⟩ := v.heightOneSpectrum.valuedAdicCompletion_surjective K
    (WithZero.exp (-((n + 1 : ℕ) : ℤ)))
  have hne : w.restrict r ≠ 0 := by
    rw [Ne, w.restrict_eq_zero_iff]
    exact hr ▸ WithZero.exp_ne_zero
  have hr' : IsOpen {y : v.adicCompletion | w.restrict y ≤ w.restrict r} :=
    Valued.isOpen_closedBall v.adicCompletion hne
  have ho : IsOpen {y : v.adicCompletion | w y ≤ w r} := by
    simpa only [w.restrict_le_iff] using hr'
  have he : (localHigherUnitGroup v (n + 1) : Set v.adicCompletionˣ) =
      (fun x : v.adicCompletionˣ => (x : v.adicCompletion) - 1) ⁻¹'
        {y | w y ≤ w r} := by
    ext x
    exact (localHigherUnitGroup_iff_valuation_sub_one_le v x (Nat.succ_pos n)).trans
      (congrArg (Valued.v ((x : v.adicCompletion) - 1) ≤ ·) hr.symm).to_iff
  rw [he]
  exact ho.preimage (Units.continuous_val.sub continuous_const)

/-- Every completed local class admits a rational representative. -/
theorem localCompletedQuotient_surjective :
    Function.Surjective ((QuotientGroup.mk' (localHigherUnitGroup v (m v))).comp
      (Units.map (algebraMap K v.adicCompletion).toMonoidHom)) := by
  let S := localHigherUnitGroup v (m v)
  let q := QuotientGroup.mk' S
  let f := Units.map (algebraMap K v.adicCompletion).toMonoidHom
  let : DiscreteTopology (v.adicCompletionˣ ⧸ S) :=
    QuotientGroup.discreteTopology (isOpen_placeHigherUnits v (m v))
  have hd : DenseRange (q.comp f) :=
    (QuotientGroup.mk'_surjective S).denseRange.comp
      (denseRange_placeCompletionUnits v) QuotientGroup.continuous_mk
  exact denseRange_discrete.mp hd

/-- Completion leaves the local quotient by congruence units unchanged. -/
def localCompletedEquiv : (Kˣ ⧸ congruenceAt m v) ≃*
    (v.adicCompletionˣ ⧸ localHigherUnitGroup v (m v)) := by
  refine QuotientGroup.liftEquiv _ (localCompletedQuotient_surjective m v) ?_
  rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  rfl

@[simp]
theorem localCompletedEquiv_mk (x : Kˣ) :
    localCompletedEquiv m v (QuotientGroup.mk x) =
      QuotientGroup.mk (Units.map (algebraMap K v.adicCompletion) x) := rfl

/-- The rational local class of a completed unit. -/
def localSymbol : v.adicCompletionˣ →* (Kˣ ⧸ congruenceAt m v) :=
  (localCompletedEquiv m v).symm.toMonoidHom.comp (QuotientGroup.mk' _)

@[simp]
theorem localCompletedEquiv_localSymbol (x : v.adicCompletionˣ) :
    localCompletedEquiv m v (localSymbol m v x) = QuotientGroup.mk x :=
  (localCompletedEquiv m v).apply_symm_apply _

@[simp]
theorem localSymbol_principal (x : Kˣ) :
    localSymbol m v (Units.map (algebraMap K v.adicCompletion) x) =
      QuotientGroup.mk x :=
  (localCompletedEquiv m v).symm_apply_apply (QuotientGroup.mk x)

theorem localSymbol_surjective : Function.Surjective (localSymbol m v) :=
  (localCompletedEquiv m v).symm.surjective.comp (QuotientGroup.mk'_surjective _)

theorem localSymbol_eq_one_iff (x : v.adicCompletionˣ) :
    localSymbol m v x = 1 ↔ x ∈ localHigherUnitGroup v (m v) := by
  rw [← (localCompletedEquiv m v).injective.eq_iff, localCompletedEquiv_localSymbol,
    map_one, QuotientGroup.eq_one_iff]

end FunctionField.RayClass
