/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Nyll.SchemeTheory.LocalGeometry.PointDimension
public import StacksFrontier.AlgebraicGeometry.FormalGeometry.Stabilization
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.RegularStalk
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.ClosedPoint
import StacksFrontier.AlgebraicGeometry.Variety.Defs.Dimension.NonemptyOpen
import StacksFrontier.RingTheory.RegularLocalRing.DepthBound

/-! # Depth and dimension on a smooth integral scheme over a field -/

public section

universe u

open CategoryTheory Stacks.Algebraization

namespace AlgebraicGeometry

/-- On a smooth integral scheme over a field the local depth and the
dimension of the closure of the point add up to the dimension of the scheme. -/
theorem depth_stalk_add_dim_closure_of_smooth
    {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p] (x : X) :
    (Module.depth (X.presheaf.stalk x) (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
      (X.presheaf.stalk x) : WithBot ℕ∞) + topologicalKrullDim (closure ({x} : Set X)) =
      topologicalKrullDim X := by
  have := isRegularLocalRing_stalk_of_smooth_over_field p x
  rw [IsRegularLocalRing.depth_eq_ringKrullDim]
  exact ringKrullDim_stalk_add_topologicalKrullDim_closure_of_isIntegral p x

private theorem depth_add_dim_gt_intCast {n : ℕ} {a : ℕ∞} {b : WithBot ℕ∞}
    (h : (((n + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ (a : WithBot ℕ∞) + b) :
    ((n : ℤ) : EInt) < enatToEInt a + krullDimToEInt b := by
  have ht : ((n : ℤ) : EInt) < ⊤ := lt_top_iff_ne_top.mpr (WithBotTop.coe_ne_top _)
  cases b using WithBot.recBotCoe with
  | bot =>
    rw [WithBot.add_bot] at h
    exact absurd (le_bot_iff.mp h) WithBot.coe_ne_bot
  | coe b =>
    rw [← WithBot.coe_add] at h
    have hab := WithBot.coe_le_coe.mp h
    cases a using ENat.recTopCoe with
    | top => cases b using ENat.recTopCoe <;> exact ht
    | coe i =>
      cases b using ENat.recTopCoe with
      | top => exact ht
      | coe j =>
        rw [← ENat.natCast_add, ENat.natCast_le_natCast] at hab
        change ((n : ℤ) : EInt) < (((i : ℤ) + (j : ℤ) : ℤ) : EInt)
        exact WithBotTop.coe_lt_coe.mpr (by omega)

/-- The depth inequality of the Lefschetz theorem for finite étale covers
(Stacks, Tag 0ELE) holds at every point, independently of the chosen divisor. -/
theorem two_lt_depth_stalk_add_dim_closure_of_smooth
    {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p] (hdim : (3 : WithBot ℕ∞) ≤ topologicalKrullDim X)
    (x : X) :
    ((2 : ℤ) : EInt) <
      enatToEInt (Module.depth (X.presheaf.stalk x)
        (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) (X.presheaf.stalk x)) +
      krullDimToEInt (topologicalKrullDim (closure ({x} : Set X))) := by
  apply depth_add_dim_gt_intCast (n := 2)
  rw [depth_stalk_add_dim_closure_of_smooth p x]
  exact hdim

/-- The local dimension bound for purity holds at every closed point
of an irreducible scheme locally of finite type and of dimension at least two. -/
theorem two_le_ringKrullDim_stalk_of_isClosed
    {k : Type u} [Field k] {X : Scheme.{u}} [IrreducibleSpace X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    (hdim : (2 : WithBot ℕ∞) ≤ topologicalKrullDim X)
    (x : X) (hx : IsClosed ({x} : Set X)) :
    (2 : WithBot ℕ∞) ≤ ringKrullDim (X.presheaf.stalk x) := by
  rw [← topologicalKrullDimAt_eq_krullDimOfRing_stalk k X p x hx,
    ← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X p x]
  exact hdim

end AlgebraicGeometry
