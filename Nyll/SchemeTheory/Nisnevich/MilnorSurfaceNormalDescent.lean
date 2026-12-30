/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceNormalPoint
public import Nyll.SchemeTheory.Nisnevich.PuncturePointDescent

/-! # Descent of branch characters at an arbitrary normal surface point -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

open RingMilnor RingMilnor.Surface MilnorSupport

attribute [local instance] smallNisnevichGrothendieck IsNormal.stalk_normal

variable {X : Scheme.{u}} {x : X} {C : Type v} [AddCommGroup C]
    [IsIntegral X] [IsNoetherian X] [IsNormal X]
    (hd : coheight x = 2) (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support)
    (φ : BranchTerms (I.stalkIdeal x) →+ C)

local notation "N" => relative (symbolsFunctor 2) I

/-- Extend a branch character to the entire relative point group. -/
def descendNormalPoint (h : HasChartExtensions hd I φ) : PointH (N) x 2 →+ C :=
  (interiorPoint hd I).liftOfSurjective (interiorPoint_surjective_of_normal hd I hi)
    ⟨φ, h.ker_le hd I hi φ⟩

theorem descendNormalPoint_interiorPoint (h : HasChartExtensions hd I φ)
    (b : BranchTerms (I.stalkIdeal x)) :
    descendNormalPoint hd I hi φ h (interiorPoint hd I b) = φ b :=
  let e := interiorPoint_surjective_of_normal hd I hi
  (interiorPoint hd I).liftOfRightInverse_comp_apply
    (Function.surjInv e) (Function.rightInverse_surjInv e) ⟨φ, h.ker_le hd I hi φ⟩ b

theorem descendNormalPoint_unique (h : HasChartExtensions hd I φ) (g : PointH (N) x 2 →+ C)
    (hg : g.comp (interiorPoint hd I) = φ) : g = descendNormalPoint hd I hi φ h := by
  apply AddMonoidHom.ext
  intro a
  obtain ⟨b, rfl⟩ := interiorPoint_surjective_of_normal hd I hi a
  rw [descendNormalPoint_interiorPoint]
  exact DFunLike.congr_fun hg b

include hi in
theorem hasChartExtensions_iff_of_normal :
    HasChartExtensions hd I φ ↔ ∃ g : PointH (N) x 2 →+ C, g.comp (interiorPoint hd I) = φ := by
  constructor
  · intro h
    exact ⟨descendNormalPoint hd I hi φ h,
      AddMonoidHom.ext (descendNormalPoint_interiorPoint hd I hi φ h)⟩
  · rintro ⟨g, rfl⟩ P _ _ _ _ y c he
    let t := restrictRelativeIso P (symbolsFunctor 2) I
    let h := relativeGermPull_surjective_of_normal I hi c hd he
    let ψ := (germPull t c 1).liftOfSurjective h ⟨_, germPull_ker_le I c⟩
    refine ⟨g.comp (ψ.comp (interiorGerm he (I.comap (schemeMap P)))), ?_, ?_⟩
    · intro b hb
      rw [← interiorGerm_ker he _ (generic_not_mem_comap I hi P),
        AddMonoidHom.mem_ker] at hb
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
        hb, map_zero, map_zero]
    · apply AddMonoidHom.ext
      intro b
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
        ← germPull_interiorGerm_eq I c hd he b, AddMonoidHom.comp_apply]
      exact congrArg g ((germPull t c 1).liftOfRightInverse_comp_apply
        (Function.surjInv h) (Function.rightInverse_surjInv h) ⟨_, germPull_ker_le I c⟩ _)

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
