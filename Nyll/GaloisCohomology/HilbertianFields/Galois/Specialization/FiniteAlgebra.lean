/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.HilbertianFields.Galois.GermAction
public import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Noetherian.Basic

/-! # Simultaneous specialization of automorphisms of a finite type algebra -/

public section

open Filter

namespace HilbertianFields

variable {I K Ω B G : Type*} [Field K] [Field Ω] [Algebra K Ω]
    [CommRing B] [Algebra.FiniteType ℤ B] [Finite G] (D : Ultrafilter I)

/-- Specialize a finite family of equivariance identities on an entire
algebra at once. Both its generators and its relations have to specialize. -/
theorem exists_equivariant_hom (a : G → (B →+* B)) (b : B →+* Germ D.toFilter Ω)
    (h : ∀ g, ∃ σ : I → Gal(Ω/K), ∀ t, germAction D σ (b t) = b (a g t)) :
    ∃ f : B →+* Ω, ∀ g, ∃ τ : Gal(Ω/K), ∀ t, τ (f t) = f (a g t) := by
  classical
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType ℤ B)
  let q := f.toRingHom
  have hq : Function.Surjective q := hf
  let P := MvPolynomial (Fin n) ℤ
  have hrep (t : B) : ∃ x : I → Ω, Germ.coeRingHom D.toFilter x = b t := by
    induction b t using Germ.inductionOn
    exact ⟨_, rfl⟩
  choose x hx using hrep
  let v (i : I) : P →+* Ω := (MvPolynomial.aeval (R := ℤ)
    (fun j : Fin n ↦ x (q (MvPolynomial.X j)) i)).toRingHom
  have hv : (Germ.coeRingHom D.toFilter).comp (RingHom.pi v) = b.comp q := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have hc : MvPolynomial.C c = (c : MvPolynomial (Fin n) ℤ) := by
        simpa only [Int.cast_id] using
          (map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) c)
      rw [hc, map_intCast, map_intCast]
    intro j
    change Germ.coeRingHom D.toFilter (fun i ↦ v i (MvPolynomial.X j)) = b (q _)
    have he (i : I) : v i (MvPolynomial.X j) = x (q (MvPolynomial.X j)) i :=
      MvPolynomial.aeval_X _ _
    exact (congrArg (Germ.coeRingHom D.toFilter) (funext he)).trans (hx _)
  have hv' (t : P) : Germ.coeRingHom D.toFilter (fun i ↦ v i t) = b (q t) :=
    DFunLike.congr_fun hv t
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (RingHom.ker q)
  have hk : ∀ᶠ i in D.toFilter, RingHom.ker q ≤ RingHom.ker (v i) := by
    have h₀ : ∀ᶠ i in D.toFilter, ∀ t : S, v i t.val = 0 := by
      apply eventually_all.mpr
      intro t
      have ht : t.val ∈ RingHom.ker q := hS ▸ Submodule.subset_span t.property
      exact Germ.coe_eq.mp ((hv' t.val).trans (by rw [RingHom.mem_ker.mp ht, map_zero]; rfl))
    exact h₀.mono fun i hi ↦ by
      rw [← hS]
      exact Submodule.span_le.mpr fun t ht ↦ hi ⟨t, ht⟩
  choose σ hσ using h
  choose r hr using (show Function.Surjective q from hq)
  have ha : ∀ᶠ i in D.toFilter, ∀ g : G, ∀ j : Fin n,
      σ g i (v i (MvPolynomial.X j)) = v i (r (a g (q (MvPolynomial.X j)))) := by
    refine eventually_all.mpr fun g ↦ eventually_all.mpr fun j ↦ ?_
    apply Germ.coe_eq.mp
    change germAction D (σ g) (Germ.coeRingHom D.toFilter (fun i ↦ v i (MvPolynomial.X j))) =
      Germ.coeRingHom D.toFilter (fun i ↦ v i (r (a g (q (MvPolynomial.X j)))))
    rw [hv', hv', hr, hσ]
  obtain ⟨i, hi, hi'⟩ := (hk.and ha).exists
  let e := q.liftOfSurjective hq ⟨v i, hi⟩
  have he (t : P) : e (q t) = v i t := q.liftOfSurjective_comp_apply hq _ t
  refine ⟨e, fun g ↦ ⟨σ g i, ?_⟩⟩
  have hw : (σ g i).toRingEquiv.toRingHom.comp (e.comp q) = e.comp ((a g).comp q) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      have hc : MvPolynomial.C c = (c : MvPolynomial (Fin n) ℤ) := by
        simpa only [Int.cast_id] using
          (map_intCast (MvPolynomial.C : ℤ →+* MvPolynomial (Fin n) ℤ) c)
      rw [hc, map_intCast, map_intCast]
    intro j
    change σ g i (e (q (MvPolynomial.X j))) = e (a g (q _))
    rw [he, hi', ← he, hr]
  intro t
  obtain ⟨p, rfl⟩ := hq t
  exact DFunLike.congr_fun hw p

end HilbertianFields
