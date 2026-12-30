/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.Pushforward
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.ResidueTrdeg

/-! # Coordinates of cycles under a locally finite type preimmersion -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.ZeroCycle

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [JacobsonSpace X] [LocallyOfFiniteType f]

theorem push_apply_of_notMem_range (a : ZeroCycle Y) (x : closedPoints X)
    (hx : x.val ∉ Set.range f) : push f a x = 0 := by
  have h : (FunLike.evalAddMonoidHom _ x).comp (push f) = 0 := by
    apply hom_ext
    intro y
    rw [AddMonoidHom.comp_apply, push_point, map_nsmul]
    have he : f.onClosedPoints y ≠ x := fun e => hx ⟨y.val, congrArg Subtype.val e⟩
    change f.residueDegree y.val • Finsupp.single (f.onClosedPoints y) (1 : ℤ) x = 0
    rw [Finsupp.single_eq_of_ne (Ne.symm he), smul_zero]
  exact DFunLike.congr_fun h a

theorem push_apply_onClosedPoints [IsPreimmersion f] (a : ZeroCycle Y) (y : closedPoints Y) :
    push f a (f.onClosedPoints y) = a y := by
  have hi : Function.Injective f.onClosedPoints := fun _ _ e =>
    Subtype.ext (f.isEmbedding.injective (congrArg Subtype.val e))
  have h : (FunLike.evalAddMonoidHom _ (f.onClosedPoints y)).comp (push f) =
      FunLike.evalAddMonoidHom (ZeroCycle Y) y := by
    apply hom_ext
    intro z
    rw [AddMonoidHom.comp_apply, push_point,
      Stacks.Chow.residueDegree_eq_one_of_isPreimmersion, one_smul]
    change Finsupp.single (f.onClosedPoints z) (1 : ℤ) (f.onClosedPoints y) =
      Finsupp.single z (1 : ℤ) y
    classical
    simp only [Finsupp.single_apply, hi.eq_iff]
  exact DFunLike.congr_fun h a

end AlgebraicGeometry.ZeroCycle
