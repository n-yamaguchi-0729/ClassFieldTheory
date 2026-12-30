/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.PointDerivation

/-! # Varying the coefficients of a free family -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

variable {k R C S ι : Type*} [Field k] [CommRing R] [CommRing C] [CommRing S]
  [Algebra k R] [Algebra k C] [Algebra k S] [Algebra R C]
  {φ : R →ₐ[k] k} {ρ : C →ₐ[k] S}

/-- A basis of a family, together with the induced basis on the fibre at a
specified rational point of its parameter space. -/
structure FreeFibre (ι : Type*) (φ : R →ₐ[k] k) (ρ : C →ₐ[k] S) [Algebra R C] where
  /-- Coefficients in the parameter ring. -/
  b : Module.Basis ι R C
  /-- Specialization to the residue field. -/
  e : Module.Basis ι k S
  /-- Compatibility on scalars. -/
  scalar (r : R) : ρ (algebraMap R C r) = algebraMap k S (φ r)
  /-- Compatibility on basis vectors. -/
  basis (i : ι) : ρ (b i) = e i

namespace FreeFibre

variable (F : FreeFibre ι φ ρ)

/-- Specialization of coordinates. -/
lemma coord (x : C) (i : ι) : F.e.repr (ρ x) i = φ (F.b.repr x i) := by
  classical
  have h (v : ι →₀ R) :
      F.e.repr (ρ (F.b.repr.symm v)) i = φ (v i) := by
    induction v using Finsupp.induction_linear with
    | zero => simp only [map_zero, zero_apply]
    | add v w hv hw => simp only [map_add, add_apply, hv, hw]
    | single j r =>
      rw [Module.Basis.repr_symm_single, Algebra.smul_def, map_mul, F.scalar, F.basis,
        ← Algebra.smul_def, map_smul, Module.Basis.repr_self, smul_apply,
        Finsupp.single_apply, Finsupp.single_apply]
      split <;> simp only [smul_eq_mul, mul_one, mul_zero, map_zero]
  simpa using h (F.b.repr x)

include F in
/-- Specialization is surjective. -/
lemma surjective : Function.Surjective ρ := by
  intro y
  refine ⟨F.b.repr.symm (Finsupp.mapRange (algebraMap k R) (map_zero _) (F.e.repr y)), ?_⟩
  apply F.e.repr.injective
  ext i
  simp only [Module.Basis.repr_symm_apply, F.coord, Module.Basis.repr_linearCombination,
      Finsupp.mapRange_apply, AlgHom.commutes, algebraMap_self, RingHom.id_apply]

variable [IsScalarTower k R C]

/-- Change every coefficient by a given linear map on the parameter ring. -/
def vary (d : R →ₗ[k] k) : C →ₗ[k] S :=
  F.e.repr.symm.toLinearMap.comp ((Finsupp.mapRange.linearMap d).comp
    (F.b.repr.toLinearMap.restrictScalars k))

/-- Coordinates of the first variation. -/
lemma coord_vary (d : R →ₗ[k] k) (x : C) (i : ι) :
    F.e.repr (F.vary d x) i = d (F.b.repr x i) := by
  simp only [vary, Module.Basis.coe_repr_symm, LinearMap.coe_comp, LinearMap.coe_restrictScalars,
      LinearEquiv.coe_toLinearMap, Function.comp_apply, Finsupp.mapRange.linearMap_apply,
      Module.Basis.repr_linearCombination, Finsupp.mapRange_apply]

/-- Infinitesimal variation of a multiple by a parameter vanishing at the point. -/
lemma vary_smul {d : R →ₗ[k] k} (hd : PointLeibniz φ d) (r : R) (hr : φ r = 0) (x : C) :
    F.vary d (r • x) = d r • ρ x := by
  apply F.e.repr.injective
  ext i
  rw [F.coord_vary, map_smul F.b.repr, smul_apply, map_smul F.e.repr, smul_apply,
    F.coord,
    smul_eq_mul, smul_eq_mul, hd, hr, zero_mul, zero_add, mul_comm]

/-- On the fibre ideal the infinitesimal variation is linear over the fibre. -/
lemma vary_mul {d : R →ₗ[k] k} (hd : PointLeibniz φ d) (x : C) (hx : ρ x = 0) (y : C) :
    F.vary d (x * y) = F.vary d x * ρ y := by
  have hz (i : ι) : φ (F.b.repr x i) = 0 := by rw [← F.coord, hx, map_zero]; rfl
  rw [← F.b.linearCombination_repr x, Finsupp.linearCombination_apply, Finsupp.sum,
    Finset.sum_mul, map_sum, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [smul_mul_assoc, F.vary_smul hd _ (hz i), F.vary_smul hd _ (hz i), map_mul,
    smul_mul_assoc]

end FreeFibre

end Algebra.CurveCovers
