/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundGlobal
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundIntegerChart
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianRayNormImage

/-! # A uniform local norm bound along horizontal curves

An integral trace on a chart gives a norm bound at a finite prime of the
number field. The common ambient boundary power is therefore sufficient
for all missing finite primes on every horizontal curve.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry IsDedekindDomain IsLocalRing
open scoped NumberField TensorProduct

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito
open scoped Arithmetic

variable {X Y T : Scheme.{u}} {U : X.Opens} {p : Y ⟶ U.toScheme} [IsFiniteEtale p]
    {K : Type u} [Field K] [NumberField K]
    {L : Type u} [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    [IsIntegral T] {j : T ⟶ Spec (.of (𝓞 K))} [IsOpenImmersion j]
    {x : T ⟶ U.toScheme}
    {g : Spec (.of (𝓞 K)) ⟶ X} (hj : j ≫ g = x ≫ U.ι)
    (hs : TraceChartFactors p (Arithmetic.genericSource K j ≫ x) L)
    (v : HeightOneSpectrum (𝓞 K))

local notation "E" => v.adicCompletion K
local notation "I" => {w : HeightOneSpectrum (𝓞 L) // finitePlaceBelow (K := K) w = v}

include hs hj in
/-- The actual exponent of the pulled-back arithmetic modulus suffices at
each prime outside the horizontal curve. -/
theorem GlobalTraceBound.exists_numberPlace_norm {r : ℕ} (h : GlobalTraceBound p r)
    (hg : g ⁻¹ᵁ U = j.opensRange) (hv : v ∉ Arithmetic.places K (Set.range j)) :
    ∃ w : I,
      let _ : Algebra E (w.val.adicCompletion L) :=
        (finitePlaceAdicCompletionMap K L v w).toAlgebra
      ClassFieldTheory.rayLocalHigherUnitGroup v
        ((Arithmetic.rayModulus K
          (horizontalModulus U K j g hg (boundaryPower U r)).val).finitePart v)
        ≤ (LocalFieldTheory.normUnits E (w.val.adicCompletion L)).range := by
  have := isDiscreteValuationRing_integerPrime K v
  obtain ⟨V, hx, f, N, n, hf, ht, hn, he⟩ :=
    h j.opensRange g hg (Set.range_nonempty j) (integerPrime K v) hv
  obtain ⟨w, hw⟩ := exists_numberPlace_norm_of_traceGerm hj hs v hx f hf ht hn
  refine ⟨w, ?_⟩
  rw [horizontalModulus_orderAt]
  exact (ClassFieldTheory.rayLocalHigherUnitGroup_antitone v he).trans hw

variable {r : ℕ} (hg : g ⁻¹ᵁ U = j.opensRange)

local notation "P" => Arithmetic.places K (Set.range j)
local notation "J" => horizontalModulus U K j g hg (boundaryPower U r)

include hj hs in
/-- All the missing local norm conditions for this one ideal. -/
theorem GlobalTraceBound.boundaryLocalNorm (h : GlobalTraceBound p r) :
    Arithmetic.boundaryLocalNorm K L P (Arithmetic.rayModulus K (J).val).finitePart :=
  fun v hv => h.exists_numberPlace_norm hj hs v hg hv

variable {Z : Scheme.{u}} [IsIntegral Z] (i : Z ⟶ Spec (.of (𝓞 L))) [IsOpenImmersion i]
    (f : Z ⟶ T) (hf : f ≫ j = i ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 L))))

local notation "Q" => Arithmetic.places L (Set.range i)
local notation "N" =>
  MonoidHom.range (ContinuousMonoidHom.toMonoidHom (Arithmetic.push K L j i f hf))
local notation "φ" => Arithmetic.maps_places K L j i f hf

include hj hs

omit [IsIntegral Z] in
/-- With positive signs at all real places the finite bound already suffices. -/
theorem GlobalTraceBound.narrow_le_push (h : GlobalTraceBound p r) :
    (RayClass.Modulus.narrowOfFinite
      (Arithmetic.rayModulus K (J).val).finitePart).congruenceSubgroup.map
      (Arithmetic.fromIdeleClass K P).toMonoidHom ≤ N :=
  Arithmetic.narrow_map_le_classNorm_range_of_localNorm K L P Q φ _
    (h.boundaryLocalNorm hj hs hg)

variable [NumberField.IsTotallyComplex K]

omit [IsIntegral Z] in
/-- On a totally imaginary horizontal curve the entire arithmetic congruence
condition is contained in the image of the original curve norm. -/
theorem GlobalTraceBound.integerRayCondition_le_push (h : GlobalTraceBound p r) :
    (integerRayCondition K j.opensRange J).toAddSubgroup ≤ (N).toAddSubgroup := by
  change (Arithmetic.modulusReduction K P (J).val
    (J).property.1 (J).property.2).toMonoidHom.ker ≤ N
  rw [Arithmetic.modulusReduction_ker]
  apply Arithmetic.ray_map_le_classNorm_range_of_localNorm K L P Q φ _
    (h.boundaryLocalNorm hj hs hg)
  intro w _
  exact (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr
    (NumberField.IsTotallyComplex.isComplex w.val) w.property).elim

/-- The lifts of henselian congruence classes may be chosen henselian. -/
theorem GlobalTraceBound.henselianReduction_ker_le_norm (h : GlobalTraceBound p r) :
    (Arithmetic.henselianModulusReduction K P (J).val
      (J).property.1 (J).property.2).toMonoidHom.ker ≤
      (Arithmetic.henselianNorm K L P Q φ).toMonoidHom.range := by
  rw [← Arithmetic.comap_classNorm_range K L P Q φ (Arithmetic.finite_missing_places K j)
    (Arithmetic.finite_missing_places L i)]
  exact fun _ hx => h.integerRayCondition_le_push hj hs hg i f hf hx

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
