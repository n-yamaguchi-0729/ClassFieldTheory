/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.Torsion
public import Nyll.AlgebraicCurves.Models.Construction.SmoothCurveThroughClosedPoints
public import Nyll.SchemeTheory.LocalGeometry.CurveChain
public import Nyll.ClassFieldTheory.HigherDimensional.Curves.DegreeZero

/-! # Torsion of degree-zero classes over a finite field -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.ChowZero

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} [ConnectedSpace X]
    (p : X ⟶ Spec (.of k)) [IsProper p]

/-- Any two closed point classes on a proper connected scheme have a common
positive multiple. Normalize a chain of curves joining the two points and
apply finiteness of the degree-zero group on each smooth proper curve. -/
theorem exists_point_multiples (x y : closedPoints X) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      m • classOf p (ZeroCycle.point x) = n • classOf p (ZeroCycle.point y) := by
  induction eqvGen_closedPoints_curve p x y with
  | rel a b h =>
    obtain ⟨Z, hd, ha, hb⟩ := h
    obtain ⟨Y, i, hi, hc, hp, hs, u, v, hu, hv⟩ :=
      exists_smooth_curve_of_irreducibleClosed p a b Z hd ha hb
    have := HigherDimensionalClassFieldTheory.Curves.finite_degreeZero (i ≫ p)
    exact exists_multiples_of_image p i a b u v hu hv
  | refl a => exact ⟨1, 1, Nat.one_pos, Nat.one_pos, rfl⟩
  | symm _ _ _ ih =>
    obtain ⟨m, n, hm, hn, he⟩ := ih
    exact ⟨n, m, hn, hm, he.symm⟩
  | trans a b c _ _ h₁ h₂ =>
    obtain ⟨m, n, hm, hn, he⟩ := h₁
    obtain ⟨s, t, hs, ht, hf⟩ := h₂
    refine ⟨s * m, n * t, Nat.mul_pos hs hm, Nat.mul_pos hn ht, ?_⟩
    rw [mul_smul, he, ← mul_smul, Nat.mul_comm s n, mul_smul, hf, mul_smul]

/-- All classes of degree zero have finite order. This also applies to
singular and reducible proper connected schemes over a finite field. -/
theorem isAddTorsion_degree_ker : IsAddTorsion (degree p).ker :=
  isAddTorsion_degree_ker_of_points p (exists_point_multiples p)

end AlgebraicGeometry.ChowZero
