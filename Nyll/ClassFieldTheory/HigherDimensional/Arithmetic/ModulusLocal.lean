/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.FullModulus
public import Nyll.ClassFieldTheory.Algebra.FractionalIdealFactorization
import Nyll.ValuedFieldTheory.Valuation.Completion.AdicCompletion

/-! # Congruence conditions for a finite ideal on a number ring

The arithmetic modulus has no infinite part. Its exponent at a place
is the multiplicity of the prime in the ideal. The geometric comparison
uses a nonzero ideal, so that the modulus is supported on a finite
closed subscheme.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]
    (I : Ideal (𝓞 K))

local notation "V" => HeightOneSpectrum (𝓞 K)

open RayClass ClassFieldTheory

/-- The finite ray modulus associated with an ideal. Its infinite part
is empty, including when there are real places. -/
def rayModulus : Modulus K :=
  Modulus.ofFinite (Finsupp.ofSupportFinite _ I.hasFiniteSupport_multiplicity)

@[simp]
theorem rayModulus_finitePart (v : V) :
    (rayModulus K I).finitePart v = multiplicity v.asIdeal I := rfl

@[simp]
theorem rayModulus_infinitePart : (rayModulus K I).infinitePart = ∅ := rfl

theorem mem_rayModulus_support_iff (hI : I ≠ ⊥) (v : V) :
    v ∈ (rayModulus K I).finitePart.support ↔ I ≤ v.asIdeal := by
  rw [Finsupp.mem_support_iff, rayModulus_finitePart,
    FractionalIdealFactorization.multiplicity_ne_zero_iff_le v hI]

theorem rayModulus_antitone {J : Ideal (𝓞 K)} (h : I ≤ J) (hI : I ≠ ⊥) :
    rayModulus K J ≤ rayModulus K I :=
  ⟨fun v => v.multiplicity_le_of_ideal_ge h hI, le_rfl⟩

/-- Rational functions invertible at the given finite place and
congruent to one to the order prescribed by the ideal. -/
def congruenceAt (v : V) : Subgroup Kˣ :=
  (rayLocalHigherUnitGroup v ((rayModulus K I).finitePart v)).comap
    ((IdeleGroup.finiteComponent v).comp (IdeleGroup.principalIdele K))

theorem congruenceAt_mono {J : Ideal (𝓞 K)} (h : I ≤ J) (hI : I ≠ ⊥) (v : V) :
    congruenceAt K I v ≤ congruenceAt K J v :=
  Subgroup.comap_mono (rayLocalHigherUnitGroup_antitone v ((rayModulus_antitone K I h hI).1 v))

open scoped WithZero

/-- The same condition measured by the normalized valuation on the
number field itself. The estimate at exponent zero is automatic for units. -/
theorem mem_congruenceAt_valuation_iff (v : V) (x : Kˣ) :
    x ∈ congruenceAt K I v ↔ v.valuation K (x : K) = 1 ∧
      v.valuation K ((x : K) - 1) ≤ WithZero.exp (-(multiplicity v.asIdeal I : ℤ)) := by
  let n := (rayModulus K I).finitePart v
  let u := IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K x)
  have hu : (u : v.adicCompletion K) = algebraMap K (v.adicCompletion K) (x : K) := rfl
  have hi : u ∈ (v.adicCompletionIntegers K).units ↔ v.valuation K (x : K) = 1 := by
    rw [HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one]
    exact congrArg (· = 1) (v.valuedAdicCompletion_eq_valuation' (K := K) (x : K)) |>.to_iff
  have he (y : (v.adicCompletionIntegers K).units) (hy : y.val = u) :
      rayLocalHigherUnitMap v n y = 1 ↔
        v.valuation K ((x : K) - 1) ≤ WithZero.exp (-(n : ℤ)) := by
    rw [rayLocalHigherUnitMap_eq_one_iff, HeightOneSpectrum.adicCompletion.mem_completionIdeal_pow]
    change Valued.v ((y.val : v.adicCompletion K) - 1) ≤ WithZero.exp (-(n : ℤ)) ↔ _
    rw [hy, hu, ← map_one (algebraMap K (v.adicCompletion K)), ← map_sub]
    exact (congrArg (· ≤ WithZero.exp (-(n : ℤ)))
      (v.valuedAdicCompletion_eq_valuation' (K := K) ((x : K) - 1))).to_iff
  change u ∈ rayLocalHigherUnitGroup v n ↔ _
  rw [mem_rayLocalHigherUnitGroup_iff_reduction_eq_one, ← hi]
  constructor
  · rintro ⟨y, hy, hm⟩
    exact ⟨hy ▸ y.property, (he y hy).mp hm⟩
  · rintro ⟨h, hv⟩
    exact ⟨⟨u, h⟩, rfl, (he _ rfl).mpr hv⟩

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
