/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenSlices

/-! # Factorization of the periodic differentials through pairwise intersections -/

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

namespace Slice

variable {w : R} (Z : Slice x y M) (Y : Slice x z N) (H : Slice x w P) (hw : w = y * z)

/-- Quotient by the first factor of the product. -/
def out : P →ₗ[R] M :=
  H.desc Z.q fun a h => by
    obtain ⟨u, v, rfl⟩ := (H.vanishes a).mp h
    exact (Z.vanishes _).mpr ⟨u, z * v, by rw [hw, mul_assoc]⟩

omit [IsLocalRing R] in
theorem out_q (a : R) : Z.out H hw (H.q a) = Z.q a := H.desc_q _ _ _

/-- Inclusion via multiplication by the first factor of the product. -/
def into : N →ₗ[R] P :=
  Y.desc (H.q.comp (LinearMap.lsmul R R y)) fun a h => by
    obtain ⟨u, v, rfl⟩ := (Y.vanishes a).mp h
    exact (H.vanishes _).mpr ⟨y * u, v, by
      change y * (x * u + z * v) = _
      rw [hw]
      ring⟩

omit [IsLocalRing R] in
theorem into_q (a : R) : Y.into H hw (Y.q a) = H.q (y * a) := Y.desc_q _ _ _

omit [IsLocalRing R] in
theorem into_injective (hx : Prime x) (hxy : ¬x ∣ y) :
    Function.Injective (Y.into H hw) := by
  refine (injective_iff_map_eq_zero _).mpr fun b hb => ?_
  obtain ⟨a, rfl⟩ := Y.surj b
  rw [into_q, H.vanishes] at hb
  obtain ⟨u, v, h⟩ := hb
  have hd : x ∣ y * (a - z * v) := by
    refine ⟨u, ?_⟩
    rw [mul_sub, h, hw, mul_assoc, add_sub_cancel_right]
  obtain ⟨t, ht⟩ := (hx.dvd_or_dvd hd).resolve_left hxy
  exact (Y.vanishes a).mpr ⟨t, v, sub_eq_iff_eq_add.mp ht⟩

omit [IsLocalRing R] in
theorem into_out_exact : Function.Exact (Y.into H hw) (Z.out H hw) := by
  intro p
  obtain ⟨a, rfl⟩ := H.surj p
  rw [out_q, Z.vanishes]
  constructor
  · rintro ⟨u, v, rfl⟩
    refine ⟨Y.q v, ?_⟩
    rw [into_q, map_add, (H.vanishes (x * u)).mpr ⟨u, 0, by rw [mul_zero, add_zero]⟩, zero_add]
  · rintro ⟨n, h⟩
    obtain ⟨b, rfl⟩ := Y.surj n
    rw [into_q] at h
    obtain ⟨u, v, hv⟩ := (H.vanishes (a - y * b)).mp (by rw [map_sub, h, sub_self])
    exact ⟨u, z * v + b, by rw [sub_eq_iff_eq_add.mp hv, hw]; ring⟩

/-- The exact sequence from splitting a product in one equation of the intersection. -/
def split (hx : Prime x) (hxy : ¬x ∣ y) : Seq R N P M where
  i := Y.into H hw
  p := Z.out H hw
  inj := Y.into_injective H hw hx hxy
  surj := fun m => by
    obtain ⟨a, rfl⟩ := Z.surj m
    exact ⟨H.q a, Z.out_q H hw a⟩
  ex := Z.into_out_exact Y H hw
  left := Y.finite
  mid := H.finite
  right := Z.finite

omit [IsLocalRing R] in
theorem into_out (hw' : w = z * y) :
    (Y.into H hw).comp (Y.out H hw') = LinearMap.lsmul R P y := by
  apply H.ext
  intro a
  rw [LinearMap.comp_apply, out_q, into_q, q_mul, LinearMap.lsmul_apply]

omit [IsLocalRing R] in
theorem out_into (hw' : w = z * y) :
    (Y.out H hw').comp (Y.into H hw) = LinearMap.lsmul R N y := by
  apply Y.ext
  intro a
  rw [LinearMap.comp_apply, into_q, out_q, q_mul, LinearMap.lsmul_apply]

end Slice

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Det
