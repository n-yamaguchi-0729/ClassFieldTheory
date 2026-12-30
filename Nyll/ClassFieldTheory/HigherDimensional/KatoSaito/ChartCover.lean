/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.AffineChart
import Nyll.EtaleFundamentalGroups.Cohomology.IntegralAffineEtaleBasis

/-! # Integral affine charts around field-valued points

An étale object over a Dedekind domain can be refined around a given
field-valued point by the spectrum of an étale domain. The refinement
keeps the original field. -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Affine

variable (R : Type u) [CommRing R] [IsDedekindDomain R]

local notation "X" => Spec (CommRingCat.of R)

variable {k : Type u} [Field k]

theorem exists_integral_chart (W : (X).Etale) (y : Spec (.of k) ⟶ W.left) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (f : chart R S ⟶ W) (σ : S →+* k), Spec.map (CommRingCat.ofHom σ) ≫ f.left = y := by
  let t := IsLocalRing.closedPoint (CommRingCat.of k)
  obtain ⟨U, hU, ht, hI⟩ := EtaleCohomology.exists_integral_affine_etale_neighborhood R W (y t)
  have hy : Set.range y ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨z, rfl⟩
    rw [Subsingleton.elim z t]
    exact ht
  let : IsAffine U.toScheme := hU
  let g : U.toScheme ⟶ X := U.ι ≫ W.hom
  have : Etale g := inferInstanceAs (Etale (U.ι ≫ W.hom))
  let S := Γ(U, ⊤)
  let φ : CommRingCat.of R ⟶ S := (Scheme.ΓSpecIso (.of R)).inv ≫ g.appTop
  let : Algebra R S := φ.hom.toAlgebra
  have he : Spec.map φ = U.toScheme.isoSpec.inv ≫ g := by
    unfold φ
    rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv]
    exact Scheme.isoSpec_inv_naturality g
  have hφ : Etale (Spec.map φ) := by
    rw [he]
    infer_instance
  have : Algebra.Etale R S :=
    RingHom.etale_algebraMap.mp ((HasRingHomProperty.Spec_iff (P := @Etale)).mp hφ)
  let f : chart R S ⟶ W :=
    MorphismProperty.Over.homMk (U.toScheme.isoSpec.inv ≫ U.ι) (by
      rw [Category.assoc]
      exact he.symm)
  let z := IsOpenImmersion.lift U.ι y hy
  let σ := Spec.preimage (z ≫ U.toScheme.isoSpec.hom)
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, f, σ.hom, ?_⟩
  change Spec.map σ ≫ U.toScheme.isoSpec.inv ≫ U.ι = y
  rw [show Spec.map σ = z ≫ U.toScheme.isoSpec.hom from Spec.map_preimage _,
    Category.assoc, Iso.hom_inv_id_assoc]
  exact IsOpenImmersion.lift_fac _ _ _

end HigherDimensionalClassFieldTheory.KatoSaito.Affine
