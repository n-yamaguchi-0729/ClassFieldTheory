/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ChartCover
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ChartCorrection

/-! # Pointed charts over a specified field-valued point -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.Affine

variable (R : Type u) [CommRing R] [IsDedekindDomain R]

local notation "X" => Spec (CommRingCat.of R)

local notation "T" => baseObject X
local notation "J" => specIdealSheafOrderIso R

omit [IsDedekindDomain R] in
theorem chart_hom_eq {W : (X).Etale} (f : W ⟶ T) : f.left = W.hom :=
  (Category.comp_id _).symm.trans (MorphismProperty.Over.w f)

/-- Refine an étale neighbourhood of a specified point to an integral
affine chart and retain the point as a map of rings. -/
theorem exists_pointed_chart {k : Type u} [Field k] (x : R →+* k)
    {W : (X).Etale} (r : W ⟶ T)
    (y : Spec (.of k) ⟶ W.left) (hy : y ≫ r.left = Spec.map (CommRingCat.ofHom x)) :
    ∃ (S : Type u) (_ : CommRing S) (_ : IsDomain S) (_ : Algebra R S) (_ : Algebra.Etale R S)
      (_ : chart R S ⟶ W) (σ : S →+* k), σ.comp (algebraMap R S) = x := by
  obtain ⟨S, _, _, _, _, f, σ, hσ⟩ := exists_integral_chart R W y
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, f, σ, ?_⟩
  have hf : f.left ≫ r.left = Spec.map (CommRingCat.ofHom (algebraMap R S)) :=
    chart_hom_eq R (f ≫ r)
  have he : CommRingCat.ofHom (algebraMap R S) ≫ CommRingCat.ofHom σ = CommRingCat.ofHom x := by
    apply Spec.map_injective
    rw [Spec.map_comp, ← hf, ← Category.assoc, hσ, hy]
  exact congrArg CommRingCat.Hom.hom he

variable (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]

local notation "η" => Spec.map (CommRingCat.ofHom (algebraMap R K))

theorem exists_compatible_fraction_field (S : Type u)
    [CommRing S] [IsDomain S] [Algebra R S] [Algebra.Etale R S] :
    ∃ (_ : Algebra K (FractionRing S)), IsScalarTower R K (FractionRing S) := by
  have hi : Function.Injective (algebraMap R (FractionRing S)) := by
    rw [IsScalarTower.algebraMap_eq R S (FractionRing S)]
    exact (IsFractionRing.injective S (FractionRing S)).comp
      (FaithfulSMul.algebraMap_injective R S)
  let g : K →+* FractionRing S := IsFractionRing.lift hi
  let : Algebra K (FractionRing S) := g.toAlgebra
  refine ⟨inferInstance, IsScalarTower.of_algebraMap_eq' ?_⟩
  exact RingHom.ext fun r => (IsFractionRing.lift_algebraMap (K := K) hi r).symm

omit [IsDedekindDomain R] in
/-- Testing agreement at a point of an affine scheme using the algebraic
residue field of its prime ideal instead of an isomorphic scheme field. -/
theorem agreeAtPoint_iff_residue {F : Sheaf (X).smallNisnevichTopology AddCommGrpCat.{u + 1}}
    (z : PrimeSpectrum R) (a b : F.obj.obj (op T)) :
    AgreeAtPoint F z a b ↔ AgreeAt F
      (Spec.map (CommRingCat.ofHom (algebraMap R z.asIdeal.ResidueField))) a b := by
  let y := Spec.map (CommRingCat.ofHom (algebraMap R z.asIdeal.ResidueField))
  let e := Scheme.Spec.residueFieldIso (.of R) z
  have he : Spec.map e.inv ≫ y = (X).fromSpecResidueField z :=
    Scheme.Spec.map_residueFieldIso_inv_eq_fromSpecResidueField (.of R) z
  change AgreeAt F ((X).fromSpecResidueField z) a b ↔ AgreeAt F y a b
  rw [← he]
  constructor
  · intro h
    have h' := h.changeField (Spec.map e.hom)
    have hi : Spec.map e.hom ≫ Spec.map e.inv ≫ y = y := by
      rw [← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]
    exact hi ▸ h'
  · exact fun h => h.changeField _

end HigherDimensionalClassFieldTheory.KatoSaito.Affine
