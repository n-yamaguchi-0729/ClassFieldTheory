/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.ChowDegree
public import Mathlib.GroupTheory.Torsion

/-! # Testing torsion on pairs of closed points -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.ChowZero

variable {k : Type u} [Field k] {X : Scheme.{u}} [Nonempty X]
    (p : X ⟶ Spec (.of k)) [IsProper p]

/-- Suppose that for every pair of closed points some positive multiples
become equal in the Chow group. Then every degree-zero class is torsion.
The multiples need not be uniformly bounded. -/
theorem isAddTorsion_degree_ker_of_points
    (h : ∀ x y : closedPoints X, ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      m • classOf p (ZeroCycle.point x) = n • classOf p (ZeroCycle.point y)) :
    IsAddTorsion (degree p).ker := by
  have := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨y, _, hy⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X))
    isClosed_univ.isLocallyClosed
  let t : closedPoints X := ⟨y, hy⟩
  let v := classOf p (ZeroCycle.point t)
  have hv : 0 < degree p v := by
    unfold v
    rw [degree_classOf, ZeroCycle.degree_point]
    exact Int.natCast_pos.mpr (p.residueDegree_pos_of_closed t)
  let Q := ChowZero p ⧸ AddSubgroup.zmultiples v
  let π : ChowZero p →+ Q := QuotientAddGroup.mk' _
  have hπ : π v = 0 := (QuotientAddGroup.eq_zero_iff _).mpr (AddSubgroup.mem_zmultiples v)
  have : (AddCommGroup.torsion Q).Normal := by
    constructor
    intro a ha b
    rwa [add_comm b a, add_assoc, add_neg_cancel, add_zero]
  have hr : (QuotientAddGroup.mk' (AddCommGroup.torsion Q)).comp π = 0 := by
    apply hom_ext p
    intro x
    obtain ⟨m, n, hm, _, he⟩ := h x t
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    refine ⟨m, hm, ?_⟩
    change m • π (classOf p (ZeroCycle.point x)) = 0
    rw [← map_nsmul, he, map_nsmul]
    exact (congrArg (n • ·) hπ).trans (smul_zero _)
  intro a
  have ht : IsOfFinAddOrder (π a.val) :=
    (QuotientAddGroup.eq_zero_iff _).mp (DFunLike.congr_fun hr a.val)
  obtain ⟨m, hm, he⟩ := ht.exists_nsmul_eq_zero
  rw [← map_nsmul] at he
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp
    ((QuotientAddGroup.eq_zero_iff _).mp he)
  have hz := congrArg (degree p) hn
  rw [map_zsmul, map_nsmul, show degree p a.val = 0 from a.property, smul_zero,
    zsmul_eq_mul, Int.cast_id] at hz
  have hn0 := (mul_eq_zero.mp hz).resolve_right hv.ne'
  rw [hn0, zero_zsmul] at hn
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, Subtype.ext hn.symm⟩

omit [Nonempty X] in
/-- A proper scheme with finite degree-zero part has a common positive
multiple for any two closed point classes. -/
theorem exists_point_multiples_of_finite [Finite (degree p).ker] (x y : closedPoints X) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      m • classOf p (ZeroCycle.point x) = n • classOf p (ZeroCycle.point y) := by
  let a := classOf p (ZeroCycle.point x)
  let b := classOf p (ZeroCycle.point y)
  let m := p.residueDegree y.val
  let n := p.residueDegree x.val
  have he : m • a - n • b ∈ (degree p).ker := by
    change degree p (m • a - n • b) = 0
    unfold a b m n
    rw [map_sub, map_nsmul, map_nsmul, degree_classOf, degree_classOf,
      ZeroCycle.degree_point, ZeroCycle.degree_point, nsmul_eq_mul, nsmul_eq_mul,
      mul_comm, sub_self]
  let t : (degree p).ker := ⟨_, he⟩
  obtain ⟨r, hr, hz⟩ := (isOfFinAddOrder_of_finite t).exists_nsmul_eq_zero
  have ht : r • (m • a - n • b) = 0 := congrArg Subtype.val hz
  rw [nsmul_sub, ← mul_smul, ← mul_smul, sub_eq_zero] at ht
  exact ⟨r * m, r * n, Nat.mul_pos hr (p.residueDegree_pos_of_closed y),
    Nat.mul_pos hr (p.residueDegree_pos_of_closed x), ht⟩

omit [Nonempty X] in
/-- Common positive multiples pass to the images of closed points, including
the residue degrees along a non-injective proper map. -/
theorem exists_multiples_of_image {Y : Scheme.{u}} (f : Y ⟶ X) [IsProper f]
    [Finite (degree (f ≫ p)).ker] (x y : closedPoints X) (u v : closedPoints Y)
    (hu : f u.val = x.val) (hv : f v.val = y.val) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      m • classOf p (ZeroCycle.point x) = n • classOf p (ZeroCycle.point y) := by
  have := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨m, n, hm, hn, he⟩ := exists_point_multiples_of_finite (f ≫ p) u v
  have h := congrArg (push (f ≫ p) p f rfl) he
  have hfu : f.onClosedPoints u = x := Subtype.ext hu
  have hfv : f.onClosedPoints v = y := Subtype.ext hv
  rw [map_nsmul, map_nsmul, push_classOf, push_classOf, ZeroCycle.push_point,
    ZeroCycle.push_point, hfu, hfv, map_nsmul, map_nsmul, ← mul_smul, ← mul_smul] at h
  exact ⟨_, _, Nat.mul_pos hm (f.residueDegree_pos_of_closed u),
    Nat.mul_pos hn (f.residueDegree_pos_of_closed v), h⟩

end AlgebraicGeometry.ChowZero
