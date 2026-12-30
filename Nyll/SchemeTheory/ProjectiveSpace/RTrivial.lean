/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.CommonChartPoint
public import Nyll.SchemeTheory.ProjectiveSpace.AffineSpace

/-! # Universal R-triviality of projective space -/

public section

universe u

open CategoryTheory TopologicalSpace HomogeneousLocalization
open Stacks.AlgebraicGeometry.ProjPolyChart (X_mem_one)

namespace AlgebraicGeometry.ProjSpace

attribute [local instance] MvPolynomial.gradedAlgebra
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj

variable (K : Type u) [Field K] (n : ℕ)
local notation "𝒜" => MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K
local notation "chart" => fun i : Fin (n + 1) ↦
  Proj.awayι 𝒜 (MvPolynomial.X i) (X_mem_one K n i) one_pos

/-- Two rational points on an arbitrary projective space are connected
through the point with all coordinates one. -/
theorem rEquivalent_sections (x y : Spec (.of K) ⟶ Proj 𝒜)
    (hx : x ≫ π K n = 𝟙 _) (hy : y ≫ π K n = 𝟙 _) :
    REquivalent (π K n) x y := by
  obtain ⟨s, hs, hall⟩ := exists_section_all_charts K n
  have step (a : Spec (.of K) ⟶ Proj 𝒜) (ha : a ≫ π K n = 𝟙 _) :
      REquivalent (π K n) a s := by
    obtain ⟨i, hi⟩ := exists_lift_to_chart K n a
    let u := IsOpenImmersion.lift (chart i) a hi
    let v := IsOpenImmersion.lift (chart i) s (hall i)
    have hu : u ≫ chart i = a := IsOpenImmersion.lift_fac _ _ _
    have hv : v ≫ chart i = s := IsOpenImmersion.lift_fac _ _ _
    rw [← hu, ← hv]
    exact rEquivalent_of_affineSpace (π K n) (Stacks.SymmetricAway.chartAlgEquiv i)
      (chart i) (awayι_comp_π K n i) u v (by rw [hu, ha]) (by rw [hv, hs])
  exact (step x hx).trans (step y hy).symm

/-- Including nonstandard coefficient maps, each fibre on field-valued
points of the projective space structure morphism is R-trivial. -/
theorem hasRTrivialFibers_π (R : Type u) [CommRing R] (n : ℕ) :
    HasRTrivialFibers (π R n) := by
  intro E _ x y h
  let t := y ≫ π R n
  let : Algebra R E := (Spec.preimage t).hom.toAlgebra
  have hp := isPullback_map R E n
  have ht : Spec.map (CommRingCat.ofHom (algebraMap R E)) = t := Spec.map_preimage t
  rw [ht] at hp
  let u := hp.lift x (𝟙 _) (h.trans (Category.id_comp _).symm)
  let v := hp.lift y (𝟙 _) (Category.id_comp _).symm
  have hu : u ≫ π E n = 𝟙 _ := hp.lift_snd _ _ _
  have hv : v ≫ π E n = 𝟙 _ := hp.lift_snd _ _ _
  have he := (rEquivalent_sections E n u v hu hv).map (map R E n) t hp.w
  have ha : u ≫ map R E n = x := hp.lift_fst _ _ _
  have hb : v ≫ map R E n = y := hp.lift_fst _ _ _
  rwa [ha, hb] at he

end AlgebraicGeometry.ProjSpace
