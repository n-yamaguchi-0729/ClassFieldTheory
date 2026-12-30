/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.Specialization.ParameterOrbit
public import Nyll.GaloisCohomology.HilbertianFields.FunctionFields.FiniteType
public import Nyll.GaloisCohomology.HilbertianFields.Rings.Affine

/-! # One orbit of marked branches with integral congruence conditions -/

public section

open Filter IntermediateField

namespace HilbertianFields

/-- Integral Hilbert parameters can all be required to be multiples
of one nonzero integer. -/
theorem exists_divisible_hilbertPoint (n : ℕ) (N : ℤ) (hN : N ≠ 0) :
    ∃ D : Ultrafilter (Fin n → ℤ),
      IsHilbertPoint ℚ (germTuple D (fun a i ↦ ((N * a i : ℤ) : ℚ))) := by
  let f (a : Fin n → ℤ) (i : Fin n) := ((N * a i : ℤ) : ℚ)
  have : (comap f (hilbertFilter ℚ (Fin n))).NeBot := by
    apply comap_neBot_iff.mpr
    intro s hs
    obtain ⟨a, ha⟩ := isHilbertianOver_int_rat.exists_mem_affine hs
      (fun _ ↦ show (N : ℚ) ≠ 0 by exact_mod_cast hN) (fun _ ↦ 0)
    refine ⟨a, ?_⟩
    simpa only [f, Int.cast_mul, algebraMap_int_eq, eq_intCast, add_zero] using ha
  obtain ⟨D, hd⟩ := Filter.exists_ultrafilter_le (comap f (hilbertFilter ℚ (Fin n)))
  have h := isHilbertPoint_iff_tendsto.mpr (show Tendsto f D.toFilter _ from
    tendsto_iff_comap.mpr hd)
  exact ⟨D, by
    have he : germAlgebra (K := ℚ) (E := ℚ) (l := D.toFilter) =
        DivisionRing.toRatAlgebra := Subsingleton.elim _ _
    rw [he] at h
    exact h⟩

variable {B Ω I : Type*} [CommRing B] [Algebra.FiniteType ℤ B]
    [Field Ω] [CharZero Ω]

omit [CharZero Ω] in
/-- Identities for all sections hold simultaneously, since the ring
is finitely generated. -/
theorem eventually_ringHom_eq (D : Ultrafilter I) (a b : I → (B →+* Ω))
    (h : ∀ t, Germ.coeRingHom D.toFilter (fun i ↦ a i t) =
      Germ.coeRingHom D.toFilter (fun i ↦ b i t)) : ∀ᶠ i in D.toFilter, a i = b i := by
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType ℤ B)
  let q := f.toRingHom
  have hv : ∀ᶠ i in D.toFilter, ∀ j : Fin n,
      a i (q (MvPolynomial.X j)) = b i (q (MvPolynomial.X j)) :=
    eventually_all.mpr (fun j ↦ Germ.coe_eq.mp (h _))
  refine hv.mono fun i hi ↦ ?_
  have he : (a i).comp q = (b i).comp q := by
    apply MvPolynomial.ringHom_ext
    · intro z
      exact DFunLike.congr_fun (RingHom.ext_int
        (((a i).comp q).comp MvPolynomial.C) (((b i).comp q).comp MvPolynomial.C)) z
    · exact hi
  exact RingHom.ext fun t ↦ by
    obtain ⟨r, rfl⟩ := (show Function.Surjective q from hf) t
    exact DFunLike.congr_fun he r

variable [IsDomain B] [CharZero B] [IsGalois ℚ Ω] [IsAlgClosed Ω]

/-- Given finitely many lifts of every integral tuple along a generically
finite projection, specialize so that all marked lifts are conjugate. -/
theorem exists_conjugate_branches {J : Type*} [Finite J]
    {n : ℕ} (y : Fin n → B) (hn : Algebra.trdeg ℤ B ≤ n) (N : ℤ) (hN : N ≠ 0)
    (b : (Fin n → ℤ) → J → (B →+* Ω))
    (hb : ∀ a j i, b a j (y i) = ((N * a i : ℤ) : Ω)) :
    ∃ a, ∀ j k, ∃ σ : Gal(Ω/ℚ), ∀ t, σ (b a j t) = b a k t := by
  obtain ⟨D, hD⟩ := exists_divisible_hilbertPoint n N hN
  let f (j : J) := (Germ.coeRingHom D.toFilter).comp (RingHom.pi (fun a ↦ b a j))
  have hf (j : J) : f j ∘ y = germMap D ∘ germTuple D (fun a i ↦ ((N * a i : ℤ) : ℚ)) := by
    funext i
    change Germ.coeRingHom D.toFilter (fun a ↦ b a j (y i)) =
      Germ.coeRingHom D.toFilter (fun a ↦ algebraMap ℚ Ω ((N * a i : ℤ) : ℚ))
    exact congrArg (Germ.coeRingHom D.toFilter)
      (funext fun a ↦ by rw [map_intCast, hb])
  suffices ∀ᶠ a in D.toFilter, ∀ j k, ∃ σ : Gal(Ω/ℚ), ∀ t, σ (b a j t) = b a k t from
    this.exists
  refine eventually_all.mpr fun j ↦ eventually_all.mpr fun k ↦ ?_
  obtain ⟨σ, hσ⟩ := hD.conjugate_maps y hn (f j) (f k) (hf j) (hf k)
  have h := eventually_ringHom_eq D
    (fun a ↦ (σ a).toRingEquiv.toRingHom.comp (b a j)) (fun a ↦ b a k) hσ
  exact h.mono fun a ha ↦ ⟨σ a, fun t ↦ DFunLike.congr_fun ha t⟩

end HilbertianFields
