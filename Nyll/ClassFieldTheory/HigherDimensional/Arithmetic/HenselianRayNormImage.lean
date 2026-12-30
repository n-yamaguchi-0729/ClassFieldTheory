/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianNormImage
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.HenselianRay
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.NormSubgroup
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.OnePlaceBaseNorm
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.Extension.InfiniteOnePlaceBaseNorm

/-! # Arithmetic ray relations in the norm image

It suffices to lift the higher units at each missing finite prime by
one completed local norm. At a real place outside the infinite part,
one real place of the extension suffices. The full conductor criterion
then gives a global norm, also on the henselian groups. -/

@[expose] public section

universe u

open scoped NumberField
open IsDedekindDomain Topology RayClass GlobalClassFieldTheory.GlobalClassFields

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]
    (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    (U : Set (HeightOneSpectrum (𝓞 K))) (V : Set (HeightOneSpectrum (𝓞 L)))
    (h : ∀ w ∈ V, finitePlaceBelow (K := K) w ∈ U)

local notation "C" => Classes K U
local notation "q" => ContinuousMonoidHom.toMonoidHom (fromIdeleClass K U)
local notation "N" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom (classNorm K L U V h))
local notation "Nₕ" =>
  MonoidHom.range (ContinuousMonoidHom.toMonoidHom (henselianNorm K L U V h))

/-- A local criterion for containment of the full ray relations.
Interior units vanish, so only the omitted primes need to be tested. -/
theorem ray_map_le_iff_local (m : Modulus K) (H : Subgroup C) (ho : IsOpen (H : Set C)) :
    m.congruenceSubgroup.map q ≤ H ↔
      (∀ v, v ∉ U → localHigherUnitClassSubgroup v (m.finitePart v) ≤ H.comap q) ∧
      (∀ v : RealPlace K, v ∉ m.infinitePart →
        (IdeleGroup.infinitePlaceIdeleClass v.val).range ≤ H.comap q) := by
  rw [Subgroup.map_le_iff_le_comap]
  constructor
  · intro hm
    exact ⟨fun v _ => (localHigherUnitClassSubgroup_le_congruenceSubgroup m v).trans hm,
      fun v hv => (infinitePlaceIdeleClass_range_le_congruenceSubgroup_of_not_mem m v hv).trans hm⟩
  rintro ⟨hf, hi⟩
  let J : ConductorialSubgroup K := ⟨H.comap q, exists_congruenceSubgroup_le_of_isOpen _
    (ho.preimage (fromIdeleClass K U).continuous)⟩
  apply (J.isDefiningModulus_iff_fullConductor_le m).mpr
  constructor
  · intro v
    change J.narrowFiniteConductor v ≤ m.finitePart v
    rw [J.narrowFiniteConductor_apply_eq_narrowFiniteLocalConductorExponent]
    apply J.narrowFiniteLocalConductorExponent_le
    by_cases hv : v ∈ U
    · have hker : interiorUnitClasses K U ≤ H.comap q := by
        exact (fromIdeleClass_ker K U).symm.le.trans (Subgroup.ker_le_comap _ _)
      exact (Subgroup.map_mono (ClassFieldTheory.rayLocalHigherUnitGroup_antitone v
        (Nat.zero_le _))).trans ((localUnits_le K U v hv).trans hker)
    exact hf v hv
  · intro v hv
    by_contra he
    exact (J.mem_fullConductorInfinitePart_iff v).mp hv (hi v he)

/-- For every omitted finite place, a single extension place has local
norm group containing all the prescribed higher units. -/
def boundaryLocalNorm (m : FiniteModulus K) : Prop :=
  ∀ v : HeightOneSpectrum (𝓞 K), v ∉ U →
    ∃ W : {w : HeightOneSpectrum (𝓞 L) // finitePlaceBelow (K := K) w = v},
      let _ : Algebra (v.adicCompletion K) (W.val.adicCompletion L) :=
        (finitePlaceAdicCompletionMap K L v W).toAlgebra
      ClassFieldTheory.rayLocalHigherUnitGroup v (m v) ≤
        (LocalFieldTheory.normUnits (v.adicCompletion K) (W.val.adicCompletion L)).range

/-- Prescribed finite local norm images, and a real lift at each real
place with no sign restriction, give the full ray subgroup in the norm image. -/
theorem ray_map_le_classNorm_range_of_localNorm (m : Modulus K)
    (hN : boundaryLocalNorm K L U m.finitePart)
    (hi : ∀ v : RealPlace K, v ∉ m.infinitePart →
      ∃ W : NumberField.InfinitePlace L, infinitePlaceBelow (K := K) W = v.val ∧ W.IsReal) :
    m.congruenceSubgroup.map q ≤ N := by
  apply (ray_map_le_iff_local K U m N (isOpen_classNorm_range K L U V h)).mpr
  rw [classNorm_comap]
  constructor
  · intro v hv
    obtain ⟨W, hn⟩ := hN v hv
    let : Algebra (v.adicCompletion K) (W.val.adicCompletion L) :=
      (finitePlaceAdicCompletionMap K L v W).toAlgebra
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, rfl⟩ := hn hx
    exact Subgroup.mem_sup_left ⟨IdeleGroup.finitePlaceIdeleClass W.val y,
      IdeleGroup.ideleClassNorm_finitePlaceIdeleClass_eq_normUnits v W y⟩
  · intro v hv
    obtain ⟨W, he, hW⟩ := hi v hv
    rw [← he]
    rintro _ ⟨x, rfl⟩
    exact Subgroup.mem_sup_left ⟨_,
      IdeleGroup.ideleClassNorm_infinitePlaceIdeleClass_infinitePlaceBaseUnitExtension_of_isReal
        W hW x⟩

/-- With positivity prescribed at every real place the finite local
condition suffices, without any splitting condition at infinity. -/
theorem narrow_map_le_classNorm_range_of_localNorm (m : FiniteModulus K)
    (hN : boundaryLocalNorm K L U m) :
    (Modulus.narrowOfFinite m).congruenceSubgroup.map q ≤ N := by
  classical
  apply ray_map_le_classNorm_range_of_localNorm K L U V h (Modulus.narrowOfFinite m) hN
  exact fun v hv => False.elim (hv (Finset.mem_univ v))

/-- Inclusion of finite ray relations, leaving all infinite coordinates
unchanged. -/
theorem finiteRayUnits_map_le_classNorm_range_of_localNorm (m : FiniteModulus K)
    (hN : boundaryLocalNorm K L U m) :
    (finiteRayUnits K m).map q ≤ N :=
  (Subgroup.map_mono (finiteRayUnits_le_narrow K m)).trans
    (narrow_map_le_classNorm_range_of_localNorm K L U V h m hN)

variable (hU : Uᶜ.Finite) (hV : Vᶜ.Finite)

include hU hV

/-- Actual henselian lifts for the full ray relations. -/
theorem henselianRayRelations_le_henselianNorm_range_of_localNorm (m : Modulus K)
    (hN : boundaryLocalNorm K L U m.finitePart)
    (hi : ∀ v : RealPlace K, v ∉ m.infinitePart →
      ∃ W : NumberField.InfinitePlace L, infinitePlaceBelow (K := K) W = v.val ∧ W.IsReal) :
    henselianRayRelations K U m ≤ Nₕ := by
  rw [← comap_classNorm_range K L U V h hU hV, ← comap_rayCongruenceSubgroup]
  exact Subgroup.comap_mono (ray_map_le_classNorm_range_of_localNorm K L U V h m hN hi)

/-- The henselian narrow ray relations under just the finite local condition. -/
theorem henselianNarrow_le_henselianNorm_range_of_localNorm (m : FiniteModulus K)
    (hN : boundaryLocalNorm K L U m) :
    henselianRayRelations K U (Modulus.narrowOfFinite m) ≤ Nₕ := by
  rw [← comap_classNorm_range K L U V h hU hV, ← comap_rayCongruenceSubgroup]
  exact Subgroup.comap_mono (narrow_map_le_classNorm_range_of_localNorm K L U V h m hN)

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
