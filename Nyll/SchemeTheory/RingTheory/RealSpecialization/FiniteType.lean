/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.RealSpecialization.Subfield
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Order.Filter.Finite

/-! # Real algebraic points on systems of integral polynomial equations -/

@[expose] public section

noncomputable section

open Filter MvPolynomial

namespace RealSpecialization

variable {A : Type*} [CommRing A]

/-- The quotient need not be a domain. Use a single index at which
all finitely many defining equations vanish. -/
private theorem descend {n : ℕ} (f : MvPolynomial (Fin n) ℤ →+* A)
    (hf : Function.Surjective f) (g : MvPolynomial (Fin n) ℤ →+* (ℕ → AlgebraicReal))
    (h : ∀ p, f p = 0 → (Germ.ofFun (g p) : Sequences) = 0) :
    Nonempty (A →+* AlgebraicReal) := by
  obtain ⟨s, hs⟩ := Ideal.fg_of_isNoetherianRing (RingHom.ker f)
  have he : ∀ᶠ m in along, ∀ p ∈ s, g p m = 0 := by
    rw [eventually_all_finset]
    intro p hp
    have hm : p ∈ RingHom.ker f := hs ▸ Ideal.subset_span hp
    exact Germ.coe_eq.mp (h p hm)
  obtain ⟨m, hm⟩ := he.exists
  let e := (Pi.evalRingHom (fun _ : ℕ => AlgebraicReal) m).comp g
  have hk : RingHom.ker f ≤ RingHom.ker e := by
    rw [← hs, Ideal.span_le]
    exact fun p hp => hm p hp
  exact ⟨(Ideal.Quotient.lift _ e hk).comp
    (RingHom.quotientKerEquivOfSurjective (f := f) hf).symm.toRingHom⟩

/-- A nonempty real locus of a finite type integral model has a point
over the real algebraic numbers. Inequations can be imposed by adjoining inverses. -/
theorem exists_algebraic_real [Algebra.FiniteType ℤ A] (h : A →+* ℝ) :
    Nonempty (A →+* AlgebraicReal) := by
  classical
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType ℤ A)
  let a (i : Fin n) := h (f (X i))
  let s := Finset.univ.image a
  let K := IntermediateField.adjoin ℚ (s : Set ℝ)
  let u (i : Fin n) : K := ⟨a i, IntermediateField.subset_adjoin _ _
    (Finset.mem_image_of_mem _ (Finset.mem_univ i))⟩
  let g := (aeval u : MvPolynomial (Fin n) ℤ →ₐ[ℤ] K).toRingHom
  have he : (algebraMap K ℝ).comp g = h.comp f.toRingHom := by
    apply ringHom_ext' (Subsingleton.elim _ _)
    intro i
    change algebraMap K ℝ (aeval u (X i : MvPolynomial (Fin n) ℤ)) = h (f (X i))
    rw [aeval_X]
    rfl
  obtain ⟨φ, _⟩ := liftable_finset s
  choose b hb using fun i => show ∃ b : ℕ → AlgebraicReal, (Germ.ofFun b : Sequences) =
    φ (u i) from Quotient.exists_rep _
  let r := (aeval b : MvPolynomial (Fin n) ℤ →ₐ[ℤ] (ℕ → AlgebraicReal)).toRingHom
  have hr : (Germ.coeRingHom along).comp r = φ.comp g := by
    apply ringHom_ext' (Subsingleton.elim _ _)
    intro i
    change Germ.ofFun (aeval b (X i : MvPolynomial (Fin n) ℤ)) =
      φ (aeval u (X i : MvPolynomial (Fin n) ℤ))
    rw [aeval_X, aeval_X, hb]
  apply descend f.toRingHom hf r
  intro p hp
  have hp' : g p = 0 := by
    apply (algebraMap K ℝ).injective
    rw [map_zero, ← RingHom.comp_apply, he, RingHom.comp_apply, hp, map_zero]
  exact (DFunLike.congr_fun hr p).trans (by rw [RingHom.comp_apply, hp', map_zero])

end RealSpecialization
