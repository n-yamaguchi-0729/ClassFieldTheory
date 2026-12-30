/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceNormalReciprocity

/-! # Finite quotients of surface characters -/

@[expose] public section

noncomputable section

universe u v w

open TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor RingMilnor.Surface

variable {X : Scheme.{u}} (I : X.IdealSheafData)
    {A : Type v} [AddCommGroup A] {B : Type w} [AddCommGroup B]
    (χ : SurfaceCharacters I A) (f : A →+ B)

/-- Apply the same change of values at every branch. -/
def postcompose : SurfaceCharacters I B :=
  fun x p => f.comp (χ x p)

theorem HasSurfaceModulus.postcompose (hχ : HasSurfaceModulus I χ) :
    HasSurfaceModulus I (MilnorSupport.postcompose I χ f) := by
  intro x p a ha
  exact (congrArg f (AddMonoidHom.mem_ker.mp (hχ x p ha))).trans (map_zero f)

theorem branchEvaluation_postcompose (x : Boundary I) :
    branchEvaluation (I.stalkIdeal x.val.val) (postcompose I χ f x) =
      f.comp (branchEvaluation (I.stalkIdeal x.val.val) (χ x)) := by
  classical
  apply DirectSum.addHom_ext
  intro p a
  rw [← putBranch_eq_of, AddMonoidHom.comp_apply, branchEvaluation_putBranch,
    branchEvaluation_putBranch]
  rfl

variable [IsIntegral X] [IsNoetherian X] [IsNormal X]

theorem surfaceCharacter_postcompose (x : Boundary I) (a : K X.functionField 2) :
    surfaceCharacter I (postcompose I χ f) x a = f (surfaceCharacter I χ x a) := by
  rw [surfaceCharacter, localCharacter, branchEvaluation_postcompose]
  rfl

attribute [local instance] IsNormal.stalk_normal

variable [JacobsonSpace X]

/-- Reciprocity at a normal boundary point after passage to a finite group.
The original group of values need not be finite. -/
theorem branchRelations_le_ker_postcompose [Finite B] (hχ : HasSurfaceModulus I χ)
    (hX : HasCommonAffine X) (hd : ∀ x : Boundary I, coheight x.val.val = 2)
    (hf : ∀ a, Function.HasFiniteSupport fun x => surfaceCharacter I χ x a)
    (hr : ∀ a, ∑ᶠ x, surfaceCharacter I χ x a = 0)
    (hi : genericPoint X ∉ I.support)
    (hdim : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞)) (z : Boundary I) :
    branchRelations (I.stalkIdeal z.val.val) ≤
      (f.comp (branchEvaluation (I.stalkIdeal z.val.val) (χ z))).ker := by
  rw [← branchEvaluation_postcompose]
  apply branchRelations_le_ker_of_normal_reciprocity I _ (hχ.postcompose I χ f) hX hd _ hi hdim z
  intro u v
  simp only [surfaceCharacter_postcompose]
  rw [← f.map_finsum (hf (fieldPair u v)), hr, map_zero]

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
