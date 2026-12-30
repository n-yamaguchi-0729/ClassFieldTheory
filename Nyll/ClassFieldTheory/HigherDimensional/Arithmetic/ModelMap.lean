/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.IntegerOpen

/-! # Morphisms between arithmetic open curves come from field embeddings -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]
variable (L : Type u) [Field L] [NumberField L]

open CategoryTheory AlgebraicGeometry
open scoped nonZeroDivisors

/-- Any map from the number ring into a number field extends over all
nonzero rational integers. -/
theorem exists_field_extension (φ : 𝓞 K →+* L) :
    ∃ σ : K →+* L, σ.comp (algebraMap (𝓞 K) K) = φ := by
  have hu : ∀ a : Algebra.algebraMapSubmonoid (𝓞 K) ℤ⁰, IsUnit (φ a.val) := by
    rintro ⟨_, n, hn, rfl⟩
    change IsUnit (φ (algebraMap ℤ (𝓞 K) n))
    rw [algebraMap_int_eq, eq_intCast, map_intCast, isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hn)
  exact ⟨IsLocalization.lift hu, RingHom.ext fun x ↦ IsLocalization.lift_eq hu x⟩

variable {X Y : Scheme.{u}} [IsIntegral Y]
    (j : X ⟶ Spec (.of (𝓞 K))) (i : Y ⟶ Spec (.of (𝓞 L))) [IsOpenImmersion i] (f : Y ⟶ X)

/-- Recover the field structure directly from the original morphism,
with the exact square on the two schemes. -/
theorem exists_algebra_of_model_map :
    ∃ _ : Algebra K L, f ≫ j = i ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 L))) := by
  obtain ⟨a, ha : Spec.map a = genericSource L i ≫ f ≫ j⟩ :=
    Spec.homEquiv.symm.surjective (genericSource L i ≫ f ≫ j)
  obtain ⟨σ, hσ⟩ := exists_field_extension K L a.hom
  let := σ.toAlgebra
  refine ⟨σ.toAlgebra, ?_⟩
  apply ext_of_isDominant (genericSource L i)
  rw [← ha, genericSource_comp_assoc, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext hσ.symm)

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
