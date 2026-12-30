/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.ParameterSpan
public import Nyll.SchemeTheory.RingTheory.CurveCovers.FreeFibre

/-! # A simultaneous spanning set is a free basis over its parameter ring -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

variable {k I κ : Type*} [Field k] {S : I → Type*} [∀ i, CommRing (S i)]
  [∀ i, Algebra k (S i)]

/-- Evaluation of a parameter function. -/
def point (R : Subalgebra k (I → k)) (i : I) : R →ₐ[k] k :=
  (Pi.evalAlgHom k (fun _ : I ↦ k) i).comp R.val

/-- Evaluation of a section of a family. -/
def special (C : Subalgebra k (∀ i, S i)) (i : I) : C →ₐ[k] S i :=
  (Pi.evalAlgHom k S i).comp C.val

/-- A subalgebra in which every element has a simultaneous expansion. -/
def IsFrame (e : ∀ i, Module.Basis κ k (S i)) (R : Subalgebra k (I → k))
    (C : Subalgebra k (∀ i, S i)) : Prop :=
  C.toSubmodule = paramSpan e R

namespace IsFrame

variable {e : ∀ i, Module.Basis κ k (S i)} {R : Subalgebra k (I → k)}
  {C : Subalgebra k (∀ i, S i)} (H : IsFrame e R C)

/-- Scalar map into the algebra of the family. -/
def params : R →ₐ[k] C :=
  (scalarSection R S).codRestrict C fun r ↦ by
    have h₁ : (1 : ∀ i, S i) ∈ paramSpan e R := H ▸ C.one_mem
    have h := scalar_mem e R r h₁
    change scalarSection R S r ∈ C.toSubmodule
    rw [H]
    simpa using h

/-- Basis vector, regarded as a section of the family. -/
def vec (j : κ) : C :=
  ⟨vector e j, show vector e j ∈ C.toSubmodule from H.symm ▸ vector_mem e R j⟩

/-- Induction using parameter multiples of the simultaneous basis. -/
theorem induction {p : C → Prop} (x : C) (hz : p 0)
    (hm : ∀ r j, p (H.params r * H.vec j))
    (ha : ∀ x y, p x → p y → p (x + y)) (hs : ∀ (a : k) x, p x → p (a • x)) : p x := by
  obtain ⟨x, hmem⟩ := x
  have h : x ∈ paramSpan e R := H ▸ (show x ∈ C.toSubmodule from hmem)
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨r, j⟩, rfl⟩ := h
    exact hm r j
  | zero => exact hz
  | add x y hx hy h₁ h₂ =>
    exact ha _ _ (h₁ (show x ∈ C.toSubmodule from H.symm ▸ hx))
      (h₂ (show y ∈ C.toSubmodule from H.symm ▸ hy))
  | smul a x hx h₁ => exact hs a _ (h₁ (show x ∈ C.toSubmodule from H.symm ▸ hx))

/-- The simultaneous basis specializes at each parameter point. -/
theorem free [Algebra R C] [IsScalarTower k R C]
    (hr : ∀ r : R, algebraMap R C r = H.params r) (i : I) :
    Nonempty (FreeFibre κ (point R i) (special C i)) := by
  have hl : LinearIndependent R H.vec := by
    rw [linearIndependent_iff']
    intro s f he j hj
    apply Subtype.ext
    funext l
    have eq : ∑ n ∈ s, (f n).val l • e l n = 0 := by
      have h := congrArg (special C l) he
      simp only [map_sum, Algebra.smul_def, hr, map_zero] at h
      simp only [Algebra.smul_def]
      exact h
    exact linearIndependent_iff'.mp (e l).linearIndependent _ _ eq j hj
  have hs : ⊤ ≤ Submodule.span R (Set.range H.vec) := by
    intro x _
    apply H.induction x (Submodule.zero_mem _)
    · intro r j
      rw [← hr, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · exact fun _ _ ↦ Submodule.add_mem _
    · exact fun _ _ ↦ Submodule.smul_of_tower_mem _ _
  refine ⟨Module.Basis.mk hl hs, e i, fun r ↦ ?_, fun j ↦ ?_⟩
  · rw [hr]; rfl
  · rw [Module.Basis.mk_apply]; rfl

end IsFrame

end Algebra.CurveCovers
