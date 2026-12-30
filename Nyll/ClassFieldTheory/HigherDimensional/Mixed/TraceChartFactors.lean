/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundChartPower
import Mathlib.RingTheory.TensorProduct.Pi

/-! # The factors of a fibre on a principal trace chart -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open scoped TensorProduct

variable {X Y : Scheme.{u}} {U V : X.Opens} (p : Y ⟶ U.toScheme)
    {K : Type u} [Field K] (b : Spec (.of K) ⟶ U.toScheme)
    (L : Type u) [Field L] [Algebra K L]

/-- On any chart containing the given point, all the factors of the fibre
algebra realize the specified field extension. -/
def TraceChartFactors : Prop :=
  ∀ {W : X.Opens} (f : Γ(X, W)) (h : TraceChart p f)
      [Algebra Γ(X, X.basicOpen f) K],
    Spec.map (CommRingCat.ofHom (algebraMap Γ(X, X.basicOpen f) K)) ≫
      (h.affine.basicOpen f).fromSpec = b ≫ U.ι →
    let _ := ((p ≫ U.ι).app (X.basicOpen f)).hom.toAlgebra
    ∃ (ι : Type u) (_ : Fintype ι),
      Nonempty (K ⊗[Γ(X, X.basicOpen f)] (traceSectionRing p f) ≃ₐ[K] (ι → L))

variable {p b L}

/-- The same factors remain after extension to any completion of the base field. -/
theorem TraceChartFactors.baseChange (h : TraceChartFactors p b L) (f : Γ(X, V))
    (hf : TraceChart p f) [Algebra Γ(X, X.basicOpen f) K]
    (he : Spec.map (CommRingCat.ofHom (algebraMap Γ(X, X.basicOpen f) K)) ≫
      (hf.affine.basicOpen f).fromSpec = b ≫ U.ι)
    (E : Type u) [Field E] [Algebra Γ(X, X.basicOpen f) E] [Algebra K E]
    [IsScalarTower Γ(X, X.basicOpen f) K E] :
    let _ := ((p ≫ U.ι).app (X.basicOpen f)).hom.toAlgebra
    ∃ (ι : Type u) (_ : Fintype ι), Nonempty
      (E ⊗[Γ(X, X.basicOpen f)] (traceSectionRing p f) ≃ₐ[E] (ι → E ⊗[K] L)) := by
  intro base
  classical
  obtain ⟨ι, hι, ⟨e⟩⟩ := h f hf he
  exact ⟨ι, hι, ⟨(Algebra.TensorProduct.cancelBaseChange
    Γ(X, X.basicOpen f) K E E (traceSectionRing p f)).symm.trans
      ((Algebra.TensorProduct.congr (AlgEquiv.refl : E ≃ₐ[E] E) e).trans
        (Algebra.TensorProduct.piRight K E E (fun _ : ι => L)))⟩⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
