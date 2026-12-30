/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundInteger
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundNumber
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundLocalChart

/-! # From a trace chart to local norms at a prime of a number ring -/

public section

universe u

open CategoryTheory AlgebraicGeometry IsDedekindDomain IsLocalRing
open scoped NumberField TensorProduct

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito

variable {X Y T : Scheme.{u}} {U V : X.Opens} {p : Y ⟶ U.toScheme} [IsFiniteEtale p]
    {K : Type u} [Field K] [NumberField K]
    {L : Type u} [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    [IsIntegral T] {j : T ⟶ Spec (.of (𝓞 K))} [IsOpenImmersion j]
    {x : T ⟶ U.toScheme}
    {g : Spec (.of (𝓞 K)) ⟶ X} (hj : j ≫ g = x ≫ U.ι)
    (hs : TraceChartFactors p (Arithmetic.genericSource K j ≫ x) L)
    (v : HeightOneSpectrum (𝓞 K))

local notation "E" => v.adicCompletion K
local notation "I" => {w : HeightOneSpectrum (𝓞 L) // finitePlaceBelow (K := K) w = v}

variable (hx : g (integerPrime K v) ∈ V) (f : Γ(X, V))

local notation "A" => X.presheaf.obj (Opposite.op V)
local notation "D" => X.presheaf.obj (Opposite.op (X.basicOpen f))
local notation "q" => CommRingCat.Hom.hom (Scheme.Hom.app (p ≫ U.ι) (X.basicOpen f))

include hj hs in
/-- The order of the trace equation in the stalk bounds a local norm group. -/
theorem exists_numberPlace_norm_of_traceGerm (hf : TraceChart p f)
    {N : ℕ} (ht : HasIntegralTrace p f N) {n : ℕ}
    (hn : traceGerm g (integerPrime K v) hx f ∉ maximalIdeal (integerStalk K v) ^ (n + 1)) :
    ∃ w : I,
      let _ : Algebra E (w.val.adicCompletion L) :=
        (finitePlaceAdicCompletionMap K L v w).toAlgebra
      ClassFieldTheory.rayLocalHigherUnitGroup v (2 * (n * N) + 1) ≤
        (LocalFieldTheory.normUnits E (w.val.adicCompletion L)).range := by
  have hgen : Spec.map (CommRingCat.ofHom (integerStalkToField K v)) ≫
      (Spec (.of (𝓞 K))).fromSpecStalk (integerPrime K v) ≫ g =
      (Arithmetic.genericSource K j ≫ x) ≫ U.ι := by
    rw [← Category.assoc, integerStalkToField_fromSpecStalk, Category.assoc, ← hj,
      ← Category.assoc, Arithmetic.genericSource_comp]
  let a := traceGerm g (integerPrime K v) hx
  let := ((integerStalkToCompletion K v).comp a).toAlgebra
  let := (q).toAlgebra
  let := ((q).comp (algebraMap A D)).toAlgebra
  obtain ⟨_, _, _, _, _, _, _, ι, _, ⟨e⟩, b, hb, ht, hm⟩ :=
    exists_local_trace_chart hs (integerStalkToField K v) (integerStalkToCompletion K v) E
      (integerStalkToCompletion_comp K v) (integerStalkToCompletion_mem_pow_iff K v)
      hgen hx f hf ht hn
  exact exists_numberPlace_norm_of_integral_trace_pow_pi L v e f b hb ht hm

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
