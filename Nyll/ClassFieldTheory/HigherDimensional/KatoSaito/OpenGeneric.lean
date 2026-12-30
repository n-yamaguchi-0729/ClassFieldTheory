/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.OpenGerms
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.GenericRepresentative

/-! # A divisor vanishes generically if the modulus is trivial there -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito.OpenBase

attribute [local instance] Scheme.smallNisnevichGrothendieck

open EtaleFundamentalGroups TopologicalSpace

variable {X : Scheme.{u}} [IsIntegral X] {V : X.Opens}
    (I : Modulus V) (hV : (V : Set X).Nonempty)
    {K : Type u} [Field K] (p : Spec (.of K) ⟶ X)
    [IsSchemeTheoreticallyDominant p] [QuasiCompact p] [IsPreimmersion p]

local notation "F" => divisorSheaf p I.val
local notation "P" => scalarDivisor p I.val (baseObject X)

omit [IsPreimmersion p] in
private theorem generic_on_chart (R : Type u) [CommRing R] [IsDedekindDomain R]
    [Algebra R K] [IsFractionRing R K] (j : Spec (.of R) ⟶ X) [IsOpenImmersion j]
    (e : Spec.map (CommRingCat.ofHom (algebraMap R K)) ≫ j = p)
    (A : Ideal R) (hA : A ≠ ⊥) (hI : I.val.comap j = specIdealSheafOrderIso R A)
    (a : Additive Kˣ) : AgreeAtPoint F (genericPoint X) (P a) 0 := by
  subst p
  let q := Spec.map (CommRingCat.ofHom (algebraMap R K))
  have := Affine.dominant_spec_fraction R K
  have hη : j (⊥ : PrimeSpectrum R) = genericPoint X := by
    have e := genericPoint_eq_of_isOpenImmersion j
    rw [genericPoint_eq_bot_of_affine] at e
    exact e
  rw [← hη]
  refine (agreeAtPoint_iff_affine j ⊥ («F» := divisorSheaf (q ≫ j) I.val) _ _).mpr ?_
  apply (agreeAt_scalar_zero_iff j q I.val _ a).mpr
  rw [hI]
  exact (Affine.agreeAtPoint_iff_residue R ⊥ _ _).mp (Affine.scalar_zero_generic R K A hA a)

include hV in
theorem generic_zero_of_chart {U : X.Opens} [hu : Nonempty U]
    (hU : IsAffineOpen U) [IsDedekindDomain (X.presheaf.obj (op U))]
    (B : globalDivisors p I.val) : AgreeAtPoint F (genericPoint X) B 0 := by
  obtain ⟨W, hw, a, ha⟩ := exists_scalar_on_dense_open p I.val B
  refine (ha _ hw).trans ?_
  let _ := chartAlgebra (U := U) p
  have := chart_fraction hU p
  exact generic_on_chart I p _ hU.fromSpec (chart_map hU p)
    _ (chart_ideal_ne_bot I hV hU (Classical.choice hu)) (comap_chart hU _) a

end HigherDimensionalClassFieldTheory.KatoSaito.OpenBase
