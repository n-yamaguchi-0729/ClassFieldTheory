/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenSyzygies

/-! # Cyclic product formula for a triple of prime equations -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Module.FiniteLength
open scoped TensorProduct

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten.Det

variable {R : Type u} [CommRing R] [IsLocalRing R]

local notation "k" => ResidueField R
local notation "δ" => Module.FiniteLength.determinant R
local notation "ℓ" => moduleLength R

variable {x y z : R} {M N P C : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    [AddCommGroup C] [Module R C]

variable {T : Type u} [AddCommGroup T] [Module R T]
    {X : Slice y z M} {Y : Slice z x N} {Z : Slice x y P}
    {i : T →ₗ[R] M} {j : T →ₗ[R] N} {l : T →ₗ[R] P}

/-- A scalar is the periodic determinant of multiplication by the second and third
equations modulo the first, computed over the ambient ring. -/
def IsIntersectionSymbol (x y z : R) (d : kˣ) : Prop :=
  ∃ (L : Type u) (_ : AddCommGroup L) (_ : Module R L) (A : Slice x (y * z) L)
    (e : Function.Exact (LinearMap.lsmul R L y) (LinearMap.lsmul R L z))
    (f : Function.Exact (LinearMap.lsmul R L z) (LinearMap.lsmul R L y)),
    periodicDeterminant _ _ e f A.finite = d

namespace Syzygies

variable (H : Syzygies X Y Z i j l) (D : Center x y z C)
    (hx : Prime x) (hy : Prime y) (hz : Prime z) (hxy : ¬x ∣ y) (hxz : ¬x ∣ z)
    (hyx : ¬y ∣ x) (hzx : ¬z ∣ x)

include H in
omit [IsLocalRing R] in
theorem anticommute {L : Type u} [AddCommGroup L] [Module R L]
    (A : Slice x (y * z) L) :
    (Z.into A (mul_comm y z)).comp (-l) = (Y.swap.into A rfl).comp j := by
  refine LinearMap.ext fun t => ?_
  obtain ⟨a, b, c, h, _, hb, hc⟩ := H.repr t
  rw [LinearMap.comp_apply, LinearMap.neg_apply, ← hc, map_neg, Slice.into_q,
    LinearMap.comp_apply, ← hb]
  have e : A.q (y * b + z * c) = 0 := by
    rw [add_assoc] at h
    rw [eq_neg_of_add_eq_zero_right h, map_neg,
      (A.vanishes _).mpr ⟨a, 0, by rw [mul_zero, add_zero]⟩, neg_zero]
  rw [map_add] at e
  exact (eq_neg_of_add_eq_zero_left e).symm.trans
    (Y.swap.into_q A (show y * z = y * z from rfl) b).symm

omit [IsLocalRing R] in
theorem commute {L : Type u} [AddCommGroup L] [Module R L]
    (A : Slice x (y * z) L) :
    (Z.toCenter D.rotate.rotate).comp (Z.out A rfl) =
      (Y.toCenter D.rotate).comp (Y.swap.out A (mul_comm y z)) := by
  apply A.ext
  intro a
  rw [LinearMap.comp_apply, Slice.out_q, Slice.toCenter_q,
    LinearMap.comp_apply, Slice.out_q]
  exact (Y.toCenter_q D.rotate a).symm

/-- The determinant on the first component is a ratio of determinants from the two others. -/
theorem compare {d u v : kˣ} (hd : IsIntersectionSymbol x y z d)
    {a : δ T} {b : δ (Slice.Image N y)} {c : δ (Slice.Image P z)} {w : δ C}
    (hb : b ≠ 0) (hc : c ≠ 0) (hw : w ≠ 0)
    (hu : IsRatio (H.rotate.ker hz hx hzx hxz) (Y.coker D.rotate) a b w u)
    (hv : IsRatio (H.rotate.rotate.ker hx hy hxy hyx) (Z.coker D.rotate.rotate) a c w v) :
    u * d = v := by
  obtain ⟨L, _, _, A, e, f, rfl⟩ := hd
  exact ratio_compare (H.rotate.ker hz hx hzx hxz) (Y.coker D.rotate)
    (H.rotate.rotate.ker hx hy hxy hyx) (Z.coker D.rotate.rotate)
    (Z.split Y.swap A rfl hx hxy) (Y.swap.split Z A (mul_comm y z) hx hxz)
    (Y.swap.into_out A rfl (mul_comm y z)) (Z.into_out A (mul_comm y z) rfl)
    e f (H.anticommute A) (Y.swap.out_into A rfl (mul_comm y z))
    (Z.out_into A (mul_comm y z) rfl).symm (commute D A) hb hc hw hu hv

end Syzygies

/-- Product formula, in terms of a choice of all three pairwise intersections. -/
theorem cyclic (X : Slice y z M) (Y : Slice z x N) (Z : Slice x y P)
    (hx : Prime x) (hy : Prime y) (hz : Prime z) (hxy : ¬x ∣ y) (hxz : ¬x ∣ z)
    (hyx : ¬y ∣ x) (hyz : ¬y ∣ z) (hzx : ¬z ∣ x) (hzy : ¬z ∣ y)
    {a b c : kˣ} (ha : IsIntersectionSymbol x y z a) (hb : IsIntersectionSymbol y z x b)
    (hc : IsIntersectionSymbol z x y c) : a * b * c = 1 := by
  obtain ⟨C, _, _, ⟨D⟩⟩ := exists_center x y z
  obtain ⟨T, _, _, i, j, l, H⟩ := exists_syzygies X Y Z
  let sx := H.ker hy hz hyz hzy
  let sy := H.rotate.ker hz hx hzx hxz
  let sz := H.rotate.rotate.ker hx hy hxy hyx
  obtain ⟨u, hu⟩ := exists_vector sx.left
  obtain ⟨w, hw⟩ := exists_vector (X.coker D).right
  obtain ⟨dx, hdx⟩ := exists_vector sx.right
  obtain ⟨dy, hdy⟩ := exists_vector sy.right
  obtain ⟨dz, hdz⟩ := exists_vector sz.right
  obtain ⟨r, hr⟩ := exists_ratio sx (X.coker D) hu hdx hw
  obtain ⟨s, hs⟩ := exists_ratio sy (Y.coker D.rotate) hu hdy hw
  obtain ⟨t, ht⟩ := exists_ratio sz (Z.coker D.rotate.rotate) hu hdz hw
  have e := H.compare D hx hy hz hxy hxz hyx hzx ha hdy hdz hw hs ht
  have f := H.rotate.compare D.rotate hy hz hx hyz hyx hzy hxy hb hdz hdx hw ht hr
  have g := H.rotate.rotate.compare D.rotate.rotate hz hx hy hzx hzy hxz hyz hc hdx hdy hw hr hs
  apply mul_left_cancel (a := s)
  rw [← mul_assoc, ← mul_assoc, e, f, g, mul_one]

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Det
