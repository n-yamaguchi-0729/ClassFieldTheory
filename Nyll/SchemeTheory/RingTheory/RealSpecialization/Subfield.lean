/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.RealSpecialization.LiftRoot
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.FieldTheory.Separable

/-! # Approximation of an entire finitely generated real subfield -/

@[expose] public section

noncomputable section

open Filter Topology Polynomial

namespace RealSpecialization

open IntermediateField

/-- The embedding retains the specified real value of every element as a limit. -/
def Liftable (K : IntermediateField ℚ ℝ) : Prop :=
  ∃ φ : K →+* Sequences, ∀ a : K, Approximates (φ a) a

theorem liftable_bot : Liftable ⊥ := by
  let e := botEquiv ℚ ℝ
  refine ⟨constant.comp ((algebraMap ℚ AlgebraicReal).comp e.toRingEquiv.toRingHom), ?_⟩
  intro a
  obtain ⟨q, rfl⟩ := e.symm.surjective a
  change Approximates (constant (algebraMap ℚ AlgebraicReal (e (e.symm q)))) (e.symm q : ℝ)
  rw [e.apply_symm_apply]
  have h : ((algebraMap ℚ AlgebraicReal q : AlgebraicReal) : ℝ) = (e.symm q : ℝ) :=
    (IsScalarTower.algebraMap_apply ℚ AlgebraicReal ℝ q).symm
  rw [← h]
  exact approximates_constant _

variable (K : IntermediateField ℚ ℝ) (x : ℝ)
    [Algebra K Sequences]
    (hφ : ∀ a : K, Approximates (algebraMap K Sequences a) a)

include hφ in
/-- An algebraic generator is sent to an actual root of its minimal polynomial.
A transcendental generator admits any convergent sequence of approximants. -/
theorem exists_simple_lift :
    ∃ f : K⟮x⟯ →ₐ[K] Sequences, Approximates (f (AdjoinSimple.gen K x)) x := by
  let ι := algebraMap K ℝ
  let φ := algebraMap K Sequences
  by_cases hx : IsAlgebraic K x
  · have hi := isAlgebraic_iff_isIntegral.mp hx
    let p := minpoly K x
    have hz : p.eval₂ ι x = 0 := minpoly.aeval K x
    have hd : (p.map ι).derivative.eval x ≠ 0 := by
      rw [derivative_map, eval_map]
      exact (minpoly.irreducible hi).separable.eval₂_derivative_ne_zero ι hz
    obtain ⟨s, hs, he⟩ :=
      exists_root_approximation ι φ hφ p x (by rwa [eval_map]) hd
    have hm : s ∈ (minpoly K x).aroots Sequences :=
      mem_aroots.mpr ⟨minpoly.ne_zero hi, by rw [aeval_def, ← eval_map]; exact he⟩
    refine ⟨(algHomAdjoinIntegralEquiv K hi).symm ⟨s, hm⟩, ?_⟩
    rwa [algHomAdjoinIntegralEquiv_symm_apply_gen]
  · obtain ⟨s, hs⟩ := exists_approximation x
    have ht : Transcendental K s := by
      rintro ⟨p, hp, he⟩
      have hn : (p.map ι).eval x ≠ 0 := by
        rw [eval_map]
        exact fun h => hx ⟨p, hp, h⟩
      exact (approximates_eval ι φ hφ p hs).ne_zero hn (by rw [eval_map]; exact he)
    let g := (RatFunc.algEquivOfTranscendental x (show Transcendental K x from hx)).symm
    let f := RatFunc.algEquivOfTranscendental s ht
    refine ⟨(adjoin K ({s} : Set Sequences)).val.comp (g.trans f).toAlgHom, ?_⟩
    change Approximates (f (g (AdjoinSimple.gen K x)) : Sequences) x
    rw [show g _ = RatFunc.X from RatFunc.algEquivOfTranscendental_symm_gen x hx,
      show (f RatFunc.X : Sequences) = s from RatFunc.algEquivOfTranscendental_X s ht]
    exact hs

include hφ in
theorem approximates_adjoin (f : K⟮x⟯ →ₐ[K] Sequences)
    (hx : Approximates (f (AdjoinSimple.gen K x)) x) :
    ∀ t : K⟮x⟯, Approximates (f t) t := by
  rintro ⟨t, ht⟩
  refine adjoin_induction K
    (motive := fun a ha => Approximates (f ⟨a, ha⟩) a) ?_ ?_ ?_ ?_ ?_ ht
  · rintro _ (rfl : _ = x)
    exact hx
  · intro a
    change Approximates (f (algebraMap K K⟮x⟯ a)) _
    rw [f.commutes]
    exact hφ a
  · intro a b ha hb h g
    change Approximates (f (⟨a, ha⟩ + ⟨b, hb⟩)) _
    rw [map_add]
    exact h.add g
  · intro a ha h
    change Approximates (f (⟨a, ha⟩ : K⟮x⟯)⁻¹) _
    by_cases h₀ : a = 0
    · subst a
      change Approximates (f (0 : K⟮x⟯)⁻¹) (0 : ℝ)⁻¹
      rw [inv_zero, map_zero, inv_zero]
      exact approximates_constant 0
    rw [map_inv₀]
    exact h.inv h₀
  · intro a b ha hb h g
    change Approximates (f (⟨a, ha⟩ * ⟨b, hb⟩)) _
    rw [map_mul]
    exact h.mul g

omit [Algebra K Sequences] in
theorem liftable_adjoin (h : Liftable K) : Liftable (K⟮x⟯.restrictScalars ℚ) := by
  obtain ⟨φ, hφ⟩ := h
  let _ : Algebra K Sequences := φ.toAlgebra
  obtain ⟨f, hf⟩ := exists_simple_lift K x hφ
  exact ⟨f.toRingHom, approximates_adjoin K x hφ f hf⟩

/-- Simultaneous specialization retaining every polynomial relation
in finitely many real generators. -/
theorem liftable_finset (s : Finset ℝ) : Liftable (adjoin ℚ (s : Set ℝ)) :=
  induction_on_adjoin_finset (motive := Liftable) s liftable_bot fun k y _ => liftable_adjoin k y

end RealSpecialization
