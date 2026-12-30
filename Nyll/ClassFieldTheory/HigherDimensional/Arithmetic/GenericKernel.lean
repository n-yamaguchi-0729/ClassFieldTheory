/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.IntegerPlaces
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.AbelianTest
public import Nyll.EtaleFundamentalGroups.Normalization.OpenRamification
public import Nyll.ProCGroups.Abelian.TopologicalAbelianizationKernel

/-! # The abelian generic kernel of an arithmetic curve -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian EtaleFundamentalGroups

variable {X : Scheme.{u}} [IsIntegral X] [IsNormalIntegral X]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (p : Spec (.of K) ⟶ X) [IsDominant p] [IsPreimmersion p] [QuasiCompact p]
    (hp : p ≫ j = Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) K)))

local notation "Ω" => SeparableClosure K
local notation "U" => places K (Set.range j)

include hp in
/-- Three equivalent descriptions of an abelian extension that is unramified
on the open, in the absolute group, global reciprocity and finite covers. -/
theorem genericKernel_test (E : IntermediateField K Ω) [FiniteDimensional K E]
    [IsAbelianGalois K E] [NumberField E] :
    ((fieldSourceAbsoluteGaloisHom K Ω p).toMonoidHom.ker ≤ E.fixingSubgroup ↔
      unitKernel K U ≤ E.fixingSubgroup) ∧
    (unitKernel K U ≤ E.fixingSubgroup ↔ IsFiniteEtale
      (Limits.pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 E)))) j)) := by
  let : Algebra (𝓞 K) Ω := ((algebraMap K Ω).comp (algebraMap (𝓞 K) K)).toAlgebra
  have : IsScalarTower (𝓞 K) K Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra (𝓞 K) E := E.algebra'
  have : IsScalarTower (𝓞 K) (𝓞 E) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower ℤ (𝓞 K) E := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : IsIntegralClosure (𝓞 E) (𝓞 K) E := IsIntegralClosure.tower_top (R := ℤ)
  have : Module.Finite (𝓞 K) (𝓞 E) := HilbertRamification.Dedekind.ringOfIntegers_moduleFinite
  have hu := (fieldSourceKernel_le_iff_unramified_open (𝓞 K) K Ω j p hp E (𝓞 E)).trans
    (unitKernel_le_iff_primes K (Set.range j) E).symm
  refine ⟨hu, hu.symm.trans ?_⟩
  rw [fieldSourceKernel_le_iff_etale_openIntegralClosure (𝓞 K) K Ω j p hp E (𝓞 E)]
  let g := Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 E)))
  have : IsFinite g := (IsFinite.SpecMap_iff _).mpr
    (RingHom.finite_algebraMap.mpr inferInstance)
  exact ⟨fun _ => ⟨⟩, fun _ => inferInstance⟩

include hp in
/-- On an open of the spectrum of the integers, the image of the generic
étale kernel in the absolute abelian Galois group is exactly the image
of the interior units by arithmetic reciprocity. -/
theorem genericKernel_image :
    (fieldSourceAbsoluteGaloisHom K Ω p).toMonoidHom.ker.map
        (TopologicalAbelianization.mk _) = unitImage K U := by
  let f := fieldSourceAbsoluteGaloisHom K Ω p
  have hc : IsClosed (f.toMonoidHom.ker : Set Gal(Ω/K)) :=
    isClosed_eq f.continuous continuous_const
  refine eq_of_finite_tests K _ _ (hc.isCompact.image
    (TopologicalAbelianization.mkₜ _).continuous).isClosed (isClosed_unitImage K U) ?_
  intro E hd ha
  let : NumberField E := NumberField.of_module_finite K E
  rw [abelian_image_le_iff]
  exact (genericKernel_test K j p hp E).1

include hp in
/-- Kernel of the actual map to the abelian fundamental group. -/
theorem genericKernel :
    (TopologicalAbelianization.map (fieldSourceAbsoluteGaloisHom K Ω p)).toMonoidHom.ker =
      unitImage K U :=
  (TopologicalAbelianization.ker_map_of_surjective _
    (fieldSourceAbsoluteGaloisHom_surjective K Ω p)).trans (genericKernel_image K j p hp)

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
