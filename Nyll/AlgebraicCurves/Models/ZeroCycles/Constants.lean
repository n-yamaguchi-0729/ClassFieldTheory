/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Models.ZeroCycles.BaseIndependence
public import Nyll.SchemeTheory.Cycles.Zero.ChowDegree
public import Nyll.SchemeTheory.Cycles.Zero.FiniteFieldExtension

/-! # Degree fibres over an intermediate field of constants -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.ChowZero

variable {k K : Type u} [Field k] [Finite k] [Field K] [Finite K] [Algebra k K]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) (q : X ⟶ Spec (.of K)) [IsProper p] [IsProper q]
    (h : q ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)) = p)

include h in
/-- For a fixed proper scheme defined over a finite extension of the base,
forgetting the larger constants scales degree by the extension degree. -/
theorem degree_changeField (a : ChowZero q) :
    degree p (changeField q p a) = (Module.finrank k K : ℤ) * degree q a := by
  obtain ⟨a, rfl⟩ := classOf_surjective q a
  rw [changeField_classOf, degree_classOf, degree_classOf, ← h,
    ZeroCycle.degree_comp_specMap, AddMonoidHom.smul_apply, nsmul_eq_mul]

/-- The classes of degree `n` over the larger field are exactly the
classes of degree `[K : k] * n` over the original field. -/
def degreeFiberChangeField (n : ℤ) :
    {a : ChowZero q // degree q a = n} ≃
      {a : ChowZero p // degree p a = (Module.finrank k K : ℤ) * n} := by
  have : Module.Finite k K := .of_finite
  have hn := (Int.natCast_pos.mpr (Module.finrank_pos (R := k) (M := K))).ne'
  refine Equiv.subtypeEquiv (changeFieldEquiv q p).toEquiv fun a ↦ ?_
  change degree q a = n ↔ degree p (changeField q p a) = _
  rw [degree_changeField p q h]
  exact ⟨congrArg ((Module.finrank k K : ℤ) * ·), mul_left_cancel₀ hn⟩

include h in
/-- When the degree over the larger field is onto, the index over the
original field is exactly the constant field degree. -/
theorem mem_degree_range_of_constants (hs : Function.Surjective (degree q)) (n : ℤ) :
    n ∈ (degree p).range ↔ (Module.finrank k K : ℤ) ∣ n := by
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨b, rfl⟩ := (changeFieldEquiv q p).surjective a
    exact ⟨degree q b, degree_changeField p q h b⟩
  · rintro ⟨m, rfl⟩
    obtain ⟨a, ha⟩ := hs m
    exact ⟨changeField q p a, by rw [degree_changeField p q h, ha]⟩

end AlgebraicGeometry.ChowZero
