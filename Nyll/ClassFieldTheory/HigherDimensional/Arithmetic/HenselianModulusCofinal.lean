/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianModulus
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianOpen
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusIdeal
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! # Cofinality of boundary congruences

The narrow conductor of an open subgroup has zero exponent throughout
the open curve. For a totally complex number field this gives cofinality
of finite ideals alone, for both the complete and the henselian classes.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

variable (U : Set (HeightOneSpectrum (𝓞 K)))

open RayClass GlobalClassFieldTheory.GlobalClassFields

local notation "C" => Classes K U
local notation "H" => henselianClasses K U
local notation "q" => ContinuousMonoidHom.toMonoidHom (fromIdeleClass K U)

/-- The narrow conductor gives an admissible finite modulus on the boundary. -/
theorem exists_narrowRayRelations_le (S : Subgroup C) (ho : IsOpen (S : Set C)) :
    ∃ m : FiniteModulus K, (∀ v ∈ U, m v = 0) ∧
      (Modulus.narrowOfFinite m).congruenceSubgroup.map q ≤ S := by
  let T : ConductorialSubgroup K := ⟨S.comap q, exists_congruenceSubgroup_le_of_isOpen _
    (ho.preimage (fromIdeleClass K U).continuous)⟩
  have hT : interiorUnitClasses K U ≤ T.val := by
    rw [← fromIdeleClass_ker]
    exact MonoidHom.ker_le_comap _ S
  have hs := (interiorUnitClasses_le_iff_conductor K U T).mp hT
  exact ⟨T.narrowFiniteConductor, fun v hv => Finsupp.notMem_support_iff.mp (hs v hv),
    Subgroup.map_le_iff_le_comap.mpr T.narrowFiniteConductor_isDefiningModulus⟩

theorem exists_henselianNarrowRayRelations_le (hU : Uᶜ.Finite) (S : Subgroup H)
    (ho : IsOpen (S : Set H)) :
    ∃ m : FiniteModulus K, (∀ v ∈ U, m v = 0) ∧
      henselianRayRelations K U (Modulus.narrowOfFinite m) ≤ S := by
  let T : OpenSubgroup H := ⟨S, ho⟩
  obtain ⟨m, hm, hle⟩ := exists_narrowRayRelations_le K U _
    (isOpen_closure_henselian K U hU T)
  refine ⟨m, hm, ?_⟩
  rw [← comap_rayCongruenceSubgroup]
  exact (Subgroup.comap_mono hle).trans (comap_closure_henselian K U T).le

/-- Without real places there are no extra sign conditions in a narrow modulus. -/
theorem rayModulus_eq_narrow_of_totallyComplex [NumberField.IsTotallyComplex K]
    (m : FiniteModulus K) :
    rayModulus K (modulusIdeal K m) = Modulus.narrowOfFinite m := by
  rw [rayModulus_modulusIdeal]
  apply Modulus.ext
  · rfl
  ext w
  exact (NumberField.InfinitePlace.not_isReal_iff_isComplex.mpr
    (NumberField.IsTotallyComplex.isComplex w.val) w.property).elim

theorem modulusIdeal_supported (m : FiniteModulus K) (hm : ∀ v ∈ U, m v = 0) :
    ∀ v ∈ U, ¬ modulusIdeal K m ≤ v.asIdeal :=
  fun v hv => mt (modulusIdeal_le_prime_iff K m v).mp (Finsupp.notMem_support_iff.mpr (hm v hv))

variable [NumberField.IsTotallyComplex K]

/-- Every open subgroup contains the kernel for a nonzero ideal
whose restriction to the open curve is the unit ideal. -/
theorem exists_modulusReduction_ker_le (S : Subgroup C) (ho : IsOpen (S : Set C)) :
    ∃ I : Ideal (𝓞 K), ∃ hI : I ≠ ⊥, ∃ h : ∀ v ∈ U, ¬ I ≤ v.asIdeal,
      (modulusReduction K U I hI h).toMonoidHom.ker ≤ S := by
  obtain ⟨m, hm, hle⟩ := exists_narrowRayRelations_le K U S ho
  refine ⟨modulusIdeal K m, modulusIdeal_ne_bot K m, modulusIdeal_supported K U m hm, ?_⟩
  rw [modulusReduction_ker, rayModulus_eq_narrow_of_totallyComplex]
  exact hle

/-- Every open henselian subgroup contains a finite ideal congruence kernel. -/
theorem exists_henselianModulusReduction_ker_le (hU : Uᶜ.Finite) (S : Subgroup H)
    (ho : IsOpen (S : Set H)) :
    ∃ I : Ideal (𝓞 K), ∃ hI : I ≠ ⊥, ∃ h : ∀ v ∈ U, ¬ I ≤ v.asIdeal,
      (henselianModulusReduction K U I hI h).toMonoidHom.ker ≤ S := by
  obtain ⟨m, hm, hle⟩ := exists_henselianNarrowRayRelations_le K U hU S ho
  refine ⟨modulusIdeal K m, modulusIdeal_ne_bot K m, modulusIdeal_supported K U m hm, ?_⟩
  rw [henselianModulusReduction_ker, rayModulus_eq_narrow_of_totallyComplex]
  exact hle

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
