/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveChain
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ClassDensity
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.DegreeIndex
public import Mathlib.GroupTheory.Torsion

/-! # Images of the geometric class group in discrete groups

Compactness in degree zero gives common positive multiples of any two
points on one curve. The curve chain and density arguments then hold
for the original class group with unrestricted ramification.
-/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    {B : Type*} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B]

section Curve

attribute [local instance] IsVariety.toIsIntegral

variable (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]

/-- An open subgroup of the full class group of an open curve has
finite index if and only if its degree image is nonzero. -/
theorem finite_curve_quotient_iff (H : AddSubgroup (CurveClasses c))
    (ho : IsOpen (H : Set (CurveClasses c))) :
    Finite (CurveClasses c ⧸ H) ↔ H.map (curveDegree c) ≠ ⊥ := by
  have hd : (curveDegree c).range ≠ ⊥ := by
    have := LocallyOfFiniteType.jacobsonSpace c
    obtain ⟨y, _, hy⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X))
      isClosed_univ.isLocallyClosed
    let x : closedPoints X := ⟨y, hy⟩
    intro he
    have ht : curveDegree c (curvePoint c x) ∈ (curveDegree c).range := ⟨_, rfl⟩
    rw [he, AddSubgroup.mem_bot, curveDegree_point] at ht
    exact (Int.natCast_pos.mpr (c.residueDegree_pos_of_closed x)).ne' ht
  rw [finite_quotient_iff_degree _ H hd, and_iff_right]
  let K := (curveDegree c).ker
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_curveDegree_ker c)
  have ho' : IsOpen (H.addSubgroupOf K : Set K) := ho.preimage continuous_subtypeVal
  have := QuotientAddGroup.discreteTopology ho'
  have : Finite (K ⧸ H.addSubgroupOf K) := finite_of_compact_of_discrete
  change (H.addSubgroupOf K).index ≠ 0
  rw [← AddSubgroup.finiteIndex_iff, AddSubgroup.finiteIndex_iff_finite_quotient]
  exact this

/-- The images of any two points of a smooth curve in a discrete
quotient have a common positive multiple. -/
theorem curve_point_multiples (φ : CurveClasses c →+ B) (hc : Continuous φ)
    (x y : closedPoints X) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ m • φ (curvePoint c x) = n • φ (curvePoint c y) := by
  let K := (curveDegree c).ker
  have hfin : Set.Finite (K.map φ : Set B) :=
    isCompact_iff_finite.mp ((isCompact_curveDegree_ker c).image hc)
  have : Finite (K.map φ) := hfin.to_subtype
  let m := c.residueDegree y.val
  let n := c.residueDegree x.val
  let a := m • curvePoint c x - n • curvePoint c y
  have ha : a ∈ K := by
    change curveDegree c a = 0
    unfold a m n
    rw [map_sub, map_nsmul, map_nsmul, curveDegree_point, curveDegree_point,
      nsmul_eq_mul, nsmul_eq_mul, mul_comm, sub_self]
  let t : K.map φ := ⟨_, a, ha, rfl⟩
  obtain ⟨r, hr, hz⟩ := (isOfFinAddOrder_of_finite t).exists_nsmul_eq_zero
  have ht : r • φ a = 0 := congrArg Subtype.val hz
  unfold a at ht
  rw [map_sub, map_nsmul, map_nsmul, nsmul_sub, ← mul_smul, ← mul_smul, sub_eq_zero] at ht
  exact ⟨_, _, Nat.mul_pos hr (c.residueDegree_pos_of_closed y),
    Nat.mul_pos hr (c.residueDegree_pos_of_closed x), ht⟩

end Curve

variable [PreconnectedSpace X] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    [QuasiCompact p] [IsSeparated p] (f : Classes p →+ B) (hf : Continuous f)

include hf

/-- Kerz–Schmidt 8.5, the chain argument. This works for a connected
scheme of finite type, even when it is reducible. -/
theorem point_multiples (x y : closedPoints X) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      m • f (cycles p (ZeroCycle.point x)) = n • f (cycles p (ZeroCycle.point y)) := by
  have := LocallyOfFiniteType.jacobsonSpace p
  induction closedCurve_chain p x y with
  | rel a b h =>
    obtain ⟨C, u, v, rfl, rfl⟩ := h
    obtain ⟨m, n, hm, hn, he⟩ := curve_point_multiples C.base (f.comp (fromCurve p C))
      (hf.comp (continuous_fromCurve p C)) u v
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, fromCurve_point, fromCurve_point,
      map_nsmul, map_nsmul, ← mul_smul, ← mul_smul] at he
    exact ⟨_, _, Nat.mul_pos hm (C.inclusion.residueDegree_pos_of_closed u),
      Nat.mul_pos hn (C.inclusion.residueDegree_pos_of_closed v), he⟩
  | refl a => exact ⟨1, 1, Nat.one_pos, Nat.one_pos, rfl⟩
  | symm _ _ _ ih =>
    obtain ⟨m, n, hm, hn, he⟩ := ih
    exact ⟨n, m, hn, hm, he.symm⟩
  | trans a b c _ _ h₁ h₂ =>
    obtain ⟨m, n, hm, hn, he⟩ := h₁
    obtain ⟨s, t, hs, ht, he'⟩ := h₂
    refine ⟨s * m, n * t, Nat.mul_pos hs hm, Nat.mul_pos hn ht, ?_⟩
    rw [mul_smul, he, ← mul_smul, Nat.mul_comm s n, mul_smul, he', mul_smul]

/-- Modulo the cyclic subgroup generated by any fixed point, the
entire image in a discrete group is torsion. -/
theorem multiple_of_point (x : closedPoints X) (a : Classes p) :
    ∃ (m : ℕ) (n : ℤ), 0 < m ∧ m • f a = n • f (cycles p (ZeroCycle.point x)) := by
  let b := f (cycles p (ZeroCycle.point x))
  let Q := B ⧸ AddSubgroup.zmultiples b
  let q : B →+ Q := QuotientAddGroup.mk' _
  let T := AddCommGroup.torsion Q
  have : T.Normal := by
    constructor
    intro a ha b
    rwa [add_comm b a, add_assoc, add_neg_cancel, add_zero]
  let r := QuotientAddGroup.mk' T
  have : DiscreteTopology Q := QuotientAddGroup.discreteTopology (isOpen_discrete _)
  have : DiscreteTopology (Q ⧸ T) := QuotientAddGroup.discreteTopology (isOpen_discrete _)
  have he : (r.comp q).comp f = 0 := by
    apply continuous_hom_ext p ((continuous_of_discreteTopology (f := r.comp q)).comp hf)
      continuous_const
    intro y
    obtain ⟨m, n, hm, _, h⟩ := point_multiples p f hf y x
    apply (QuotientAddGroup.eq_zero_iff _).mpr
    apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    refine ⟨m, hm, ?_⟩
    change m • q (f (cycles p (ZeroCycle.point y))) = 0
    rw [← map_nsmul, h]
    exact (QuotientAddGroup.eq_zero_iff _).mpr
      (nsmul_mem (AddSubgroup.mem_zmultiples b) n)
  have ht : IsOfFinAddOrder (q (f a)) :=
    (QuotientAddGroup.eq_zero_iff _).mp (DFunLike.congr_fun he a)
  obtain ⟨m, hm, h⟩ := ht.exists_nsmul_eq_zero
  rw [← map_nsmul] at h
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.mp ((QuotientAddGroup.eq_zero_iff _).mp h)
  exact ⟨m, n, hm, hn.symm⟩

/-- The degree-zero part has torsion image in any discrete group.
No finite exponent is assumed here. -/
theorem torsion_of_degree_zero [Nonempty X] (a : Classes p) (ha : degree p a = 0) :
    IsOfFinAddOrder (f a) := by
  have := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨y, _, hy⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X))
    isClosed_univ.isLocallyClosed
  let x : closedPoints X := ⟨y, hy⟩
  obtain ⟨m, n, hm, he⟩ := multiple_of_point p (f.prod (degree p))
    (hf.prodMk (continuous_degree p)) x a
  have hd : m • degree p a = n • degree p (cycles p (ZeroCycle.point x)) :=
    congrArg Prod.snd he
  rw [ha, smul_zero, degree_cycles, ZeroCycle.degree_point, zsmul_eq_mul, Int.cast_id] at hd
  have hn := (mul_eq_zero.mp hd.symm).resolve_right
    (Int.natCast_pos.mpr (p.residueDegree_pos_of_closed x)).ne'
  subst n
  rw [zero_smul] at he
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, congrArg Prod.fst he⟩

/-- Killing one element of nonzero degree is enough to make the entire
image torsion. -/
theorem torsion_of_nonzero_degree [Nonempty X] {a : Classes p}
    (ha : f a = 0) (hd : degree p a ≠ 0) (b : Classes p) : IsOfFinAddOrder (f b) := by
  have hz : degree p (degree p a • b - degree p b • a) = 0 := by
    rw [map_sub, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, Int.cast_id, Int.cast_id,
      mul_comm, sub_self]
  have ht := torsion_of_degree_zero p f hf _ hz
  rw [map_sub, map_zsmul, map_zsmul, ha, smul_zero, sub_zero] at ht
  obtain ⟨n, hn, he⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.mp ht
  rw [smul_smul] at he
  exact isOfFinAddOrder_iff_zsmul_eq_zero.mpr ⟨_, mul_ne_zero hn hd, he⟩

omit hf in
/-- The discrete quotient by an open subgroup of nonzero degree is a
torsion group. It need not have a uniform exponent by this argument. -/
theorem quotient_torsion [Nonempty X] (H : AddSubgroup (Classes p))
    (ho : IsOpen (H : Set (Classes p))) (hd : H.map (degree p) ≠ ⊥) :
    IsAddTorsion (Classes p ⧸ H) := by
  have := QuotientAddGroup.discreteTopology ho
  obtain ⟨x, hx⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp hd
  obtain ⟨a, ha, he⟩ := x.property
  have hne : degree p a ≠ 0 := fun e ↦ hx (Subtype.ext (he.symm.trans e))
  intro b
  obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective H b
  exact torsion_of_nonzero_degree p (QuotientAddGroup.mk' H) QuotientAddGroup.continuous_mk
    ((QuotientAddGroup.eq_zero_iff _).mpr ha) hne b

omit hf in
/-- Kerz–Schmidt 8.5. Every closed point has a positive multiple in the
subgroup and the inverse image on each normalized curve has finite index. -/
theorem finite_point_and_curve_quotients [Nonempty X] (H : AddSubgroup (Classes p))
    (ho : IsOpen (H : Set (Classes p))) (hd : H.map (degree p) ≠ ⊥) :
    (∀ x : closedPoints X, ∃ n : ℕ, 0 < n ∧ n • cycles p (ZeroCycle.point x) ∈ H) ∧
    ∀ C : ClosedCurve p, Finite (CurveClasses C.base ⧸ H.comap (fromCurve p C)) := by
  have h (a : Classes p) : ∃ n : ℕ, 0 < n ∧ n • a ∈ H := by
    obtain ⟨n, hn, he⟩ :=
      (quotient_torsion p H ho hd (QuotientAddGroup.mk' H a)).exists_nsmul_eq_zero
    rw [← map_nsmul] at he
    exact ⟨n, hn, (QuotientAddGroup.eq_zero_iff _).mp he⟩
  refine ⟨fun x ↦ h _, fun C ↦ ?_⟩
  have hc := (isOpen_subgroup_iff p H).mp ho C
  apply (finite_curve_quotient_iff C.base (H.comap (fromCurve p C)) hc).mpr
  have := LocallyOfFiniteType.jacobsonSpace C.base
  obtain ⟨t, _, ht⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := C.normalized))
    isClosed_univ.isLocallyClosed
  let x : closedPoints C.normalized := ⟨t, ht⟩
  obtain ⟨n, hn, he⟩ := h (fromCurve p C (curvePoint C.base x))
  rw [← map_nsmul] at he
  intro hbot
  have hm : curveDegree C.base (n • curvePoint C.base x) ∈
      (H.comap (fromCurve p C)).map (curveDegree C.base) := ⟨_, he, rfl⟩
  rw [hbot, AddSubgroup.mem_bot, map_nsmul, curveDegree_point, nsmul_eq_mul] at hm
  exact (mul_pos (Int.natCast_pos.mpr hn)
    (Int.natCast_pos.mpr (C.base.residueDegree_pos_of_closed x))).ne' hm

end HigherDimensionalClassFieldTheory.Wiesend
