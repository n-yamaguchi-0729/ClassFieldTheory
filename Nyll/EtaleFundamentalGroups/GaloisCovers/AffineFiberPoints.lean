/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.GeometricPointFactors
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.TensorProduct.Basic

/-! # Field-valued points of an affine fibre

We pass between commutative squares of affine schemes and the corresponding
maps out of the tensor product. The generic component criterion detects
a product of copies of a prescribed extension.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open scoped TensorProduct

namespace AlgebraicGeometry.FiniteEtale

variable {D B K L Ω : Type u} [CommRing D] [CommRing B] [Algebra D B]
    [Field K] [Algebra D K] [Field L] [Algebra K L] [Field Ω] [Algebra K Ω]

local notation "iDB" => Spec.map (CommRingCat.ofHom (algebraMap D B))
local notation "iDK" => Spec.map (CommRingCat.ofHom (algebraMap D K))
local notation "iKL" => Spec.map (CommRingCat.ofHom (algebraMap K L))
local notation "iKΩ" => Spec.map (CommRingCat.ofHom (algebraMap K Ω))

/-- The scheme map to the original affine chart induced by an algebra map
from the fibre ring. -/
def fibrePointOfTensor (t : K ⊗[D] B →ₐ[K] L) :
    Spec (.of L) ⟶ Spec (.of B) :=
  Spec.map (CommRingCat.ofHom
    (t.toRingHom.comp Algebra.TensorProduct.includeRightRingHom))

theorem fibrePointOfTensor_comp (t : K ⊗[D] B →ₐ[K] L) :
    fibrePointOfTensor t ≫ iDB = iKL ≫ iDK := by
  unfold fibrePointOfTensor
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext x
  change t (Algebra.TensorProduct.includeRight (algebraMap D B x)) =
    algebraMap K L (algebraMap D K x)
  rw [AlgHom.commutes, IsScalarTower.algebraMap_apply D K, t.commutes]

theorem fibrePointOfTensor_injective :
    Function.Injective (fibrePointOfTensor (D := D) (K := K) (B := B) (L := L)) := by
  intro t s h
  let : Algebra D L := ((algebraMap K L).comp (algebraMap D K)).toAlgebra
  have : IsScalarTower D K L := IsScalarTower.of_algebraMap_eq' rfl
  apply Algebra.TensorProduct.ext_ring
  ext x
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective h)) x

theorem fibrePointOfTensor_postcomp (t : K ⊗[D] B →ₐ[K] L) (s : L →ₐ[K] Ω) :
    fibrePointOfTensor (s.comp t) =
      Spec.map (CommRingCat.ofHom s.toRingHom) ≫ fibrePointOfTensor t := by
  unfold fibrePointOfTensor
  rw [← Spec.map_comp]
  rfl

theorem exists_fibrePointOfTensor (a : Spec (.of L) ⟶ Spec (.of B))
    (ha : a ≫ iDB = iKL ≫ iDK) :
    ∃ t : K ⊗[D] B →ₐ[K] L, fibrePointOfTensor t = a := by
  let : Algebra D L := ((algebraMap K L).comp (algebraMap D K)).toAlgebra
  have : IsScalarTower D K L := IsScalarTower.of_algebraMap_eq' rfl
  let r := Spec.preimage a
  have he : CommRingCat.ofHom (algebraMap D B) ≫ r =
      CommRingCat.ofHom (algebraMap D K) ≫ CommRingCat.ofHom (algebraMap K L) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_comp, show Spec.map r = a from Spec.map_preimage _]
    exact ha
  let f : B →ₐ[D] L := { r.hom with
    commutes' := fun x => RingHom.congr_fun (congrArg CommRingCat.Hom.hom he) x }
  refine ⟨AlgHom.liftEquiv D K B L f, ?_⟩
  have ht : CommRingCat.ofHom
      ((AlgHom.liftEquiv D K B L f).toRingHom.comp
        Algebra.TensorProduct.includeRightRingHom) = r := by
    ext x
    change (AlgHom.liftEquiv D K B L f) (1 ⊗ₜ[D] x) = f x
    rw [AlgHom.liftEquiv_tmul, one_smul]
  unfold fibrePointOfTensor
  rw [ht]
  exact Spec.map_preimage _

variable (D B K L Ω) [FiniteDimensional K L] [Algebra.IsSeparable K L]
    [IsAlgClosed Ω] [Algebra.Etale D B] [Module.Finite D B]

/-- Criterion on affine point lifts giving a product of field extensions. -/
theorem exists_pi_of_affine_fibre_lifts (u : L →ₐ[K] Ω)
    (h : ∀ a : Spec (.of Ω) ⟶ Spec (.of B), a ≫ iDB = iKΩ ≫ iDK →
      ∃ b : Spec (.of L) ⟶ Spec (.of B), b ≫ iDB = iKL ≫ iDK ∧
        Spec.map (CommRingCat.ofHom u.toRingHom) ≫ b = a ∧
        ∀ r s : L →ₐ[K] Ω, Spec.map (CommRingCat.ofHom r.toRingHom) ≫ b =
          Spec.map (CommRingCat.ofHom s.toRingHom) ≫ b → r = s) :
    ∃ (ι : Type u) (_ : Fintype ι), Nonempty (K ⊗[D] B ≃ₐ[K] (ι → L)) := by
  apply Algebra.FormallyEtale.exists_equiv_pi_of_geometric_points K L Ω
  intro t
  obtain ⟨b, hb, hu, hi⟩ := h (fibrePointOfTensor t) (fibrePointOfTensor_comp t)
  obtain ⟨φ, rfl⟩ := exists_fibrePointOfTensor b hb
  refine ⟨φ, u, fibrePointOfTensor_injective ?_, ?_⟩
  · rw [fibrePointOfTensor_postcomp, hu]
  · intro r s e
    apply hi
    rw [← fibrePointOfTensor_postcomp, ← fibrePointOfTensor_postcomp]
    exact congrArg fibrePointOfTensor e

end AlgebraicGeometry.FiniteEtale
