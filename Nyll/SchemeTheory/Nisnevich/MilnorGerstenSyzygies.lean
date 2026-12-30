/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenIntersection

/-! # The common first Koszul homology of three pairwise intersections -/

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

/-- Presentation of the common kernel by the first syzygies of the triple of equations. -/
structure Syzygies (X : Slice y z M) (Y : Slice z x N) (Z : Slice x y P)
    (i : T →ₗ[R] M) (j : T →ₗ[R] N) (l : T →ₗ[R] P) : Prop where
  /-- Vanishing on all three projections detects zero. -/
  zero : ∀ t, i t = 0 → j t = 0 → l t = 0 → t = 0
  /-- A simultaneous lift of the three components to a relation in the ring. -/
  repr : ∀ t, ∃ a b c, x * a + y * b + z * c = 0 ∧
    X.q a = i t ∧ Y.q b = j t ∧ Z.q c = l t
  /-- Every relation yields a class. -/
  lift : ∀ a b c, x * a + y * b + z * c = 0 →
    ∃ t, X.q a = i t ∧ Y.q b = j t ∧ Z.q c = l t

omit [IsLocalRing R] in
theorem exists_syzygies (X : Slice y z M) (Y : Slice z x N) (Z : Slice x y P) :
    ∃ (T : Type u) (_ : AddCommGroup T) (_ : Module R T)
      (i : T →ₗ[R] M) (j : T →ₗ[R] N) (l : T →ₗ[R] P), Syzygies X Y Z i j l := by
  let W : Submodule R (M × N × P) :=
    { carrier := {p | ∃ a b c, x * a + y * b + z * c = 0 ∧
        X.q a = p.1 ∧ Y.q b = p.2.1 ∧ Z.q c = p.2.2}
      zero_mem' := ⟨0, 0, 0, by rw [mul_zero, mul_zero, mul_zero, add_zero, add_zero],
        map_zero _, map_zero _, map_zero _⟩
      add_mem' := by
        rintro p q ⟨a, b, c, h, ha, hb, hc⟩ ⟨d, e, f, g, hd, he, hf⟩
        refine ⟨a + d, b + e, c + f, ?_, (map_add _ _ _).trans (congrArg₂ (· + ·) ha hd),
          (map_add _ _ _).trans (congrArg₂ (· + ·) hb he),
          (map_add _ _ _).trans (congrArg₂ (· + ·) hc hf)⟩
        calc
          _ = (x * a + y * b + z * c) + (x * d + y * e + z * f) := by ring
          _ = 0 := by rw [h, g, add_zero]
      smul_mem' := by
        rintro t p ⟨a, b, c, h, ha, hb, hc⟩
        refine ⟨t * a, t * b, t * c, ?_, (X.q_mul _ _).trans (congrArg (t • ·) ha),
          (Y.q_mul _ _).trans (congrArg (t • ·) hb),
          (Z.q_mul _ _).trans (congrArg (t • ·) hc)⟩
        calc
          _ = t * (x * a + y * b + z * c) := by ring
          _ = 0 := by rw [h, mul_zero] }
  let a := (LinearMap.snd R M (N × P)).comp W.subtype
  refine ⟨W, inferInstance, inferInstance, (LinearMap.fst R M (N × P)).comp W.subtype,
    (LinearMap.fst R N P).comp a, (LinearMap.snd R N P).comp a, ?_⟩
  refine ⟨fun t h₁ h₂ h₃ => Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃)),
    fun t => t.property, fun u v w h => ?_⟩
  exact ⟨⟨(X.q u, Y.q v, Z.q w), u, v, w, h, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩

namespace Syzygies

variable (H : Syzygies X Y Z i j l)

include H

omit [IsLocalRing R] in
theorem rotate : Syzygies Y Z X j l i where
  zero t a b c := H.zero t c a b
  repr t := by
    obtain ⟨a, b, c, h, ha, hb, hc⟩ := H.repr t
    exact ⟨b, c, a, (show _ = x * a + y * b + z * c by ac_rfl).trans h, hb, hc, ha⟩
  lift b c a h := by
    obtain ⟨t, ha, hb, hc⟩ := H.lift a b c ((show _ = y * b + z * c + x * a by ac_rfl).trans h)
    exact ⟨t, hb, hc, ha⟩

omit [IsLocalRing R] in
theorem injective (hy : Prime y) (hz : Prime z) (hyz : ¬y ∣ z) (hzy : ¬z ∣ y) :
    Function.Injective i := by
  refine (injective_iff_map_eq_zero _).mpr fun t ht => ?_
  obtain ⟨a, b, c, h, ha, hb, hc⟩ := H.repr t
  obtain ⟨u, v, rfl⟩ := (X.vanishes a).mp (ha.trans ht)
  have h' : y * (b + x * u) = -(z * (c + x * v)) := by
    rw [eq_neg_iff_add_eq_zero]
    calc
      _ = x * (y * u + z * v) + y * b + z * c := by ring
      _ = 0 := h
  have h₁ : z ∣ y * (b + x * u) := ⟨-(c + x * v), by rw [h', mul_neg]⟩
  have h₂ : y ∣ z * (c + x * v) := ⟨-(b + x * u), by rw [mul_neg, h', neg_neg]⟩
  obtain ⟨d, hd⟩ := (hz.dvd_or_dvd h₁).resolve_left hzy
  obtain ⟨e, he⟩ := (hy.dvd_or_dvd h₂).resolve_left hyz
  refine H.zero t ht (hb.symm.trans ((Y.vanishes b).mpr ⟨d, -u, ?_⟩))
    (hc.symm.trans ((Z.vanishes c).mpr ⟨-v, e, ?_⟩))
  · rw [← hd, mul_neg, add_neg_cancel_right]
  · rw [← he, mul_neg]
    abel

omit [IsLocalRing R] in
theorem exact : Function.Exact i (LinearMap.lsmul R M x) := by
  intro m
  constructor
  · intro h
    obtain ⟨a, rfl⟩ := X.surj m
    obtain ⟨b, c, hb⟩ := (X.vanishes (x * a)).mp ((X.q_mul x a).trans h)
    obtain ⟨t, ht, _⟩ := H.lift a (-b) (-c) (by rw [hb, mul_neg, mul_neg]; abel)
    exact ⟨t, ht.symm⟩
  · rintro ⟨t, rfl⟩
    obtain ⟨a, b, c, h, ha, _⟩ := H.repr t
    rw [LinearMap.lsmul_apply, ← ha, ← X.q_mul]
    exact (X.vanishes _).mpr ⟨-b, -c, by
      rw [mul_neg, mul_neg, ← neg_add]
      exact eq_neg_of_add_eq_zero_left (by rw [← add_assoc, h])⟩

/-- The first syzygies furnish the kernel of multiplication on a pairwise intersection. -/
def ker (hy : Prime y) (hz : Prime z) (hyz : ¬y ∣ z) (hzy : ¬z ∣ y) :
    Seq R T M (Slice.Image M x) where
  i := i
  p := (LinearMap.lsmul R M x).rangeRestrict
  inj := H.injective hy hz hyz hzy
  surj := LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict _)
  ex := by
    rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict]
    exact H.exact.linearMap_ker_eq
  left := X.finite.of_injective (H.injective hy hz hyz hzy)
  mid := X.finite
  right := X.finite.of_injective (Slice.Image M x).subtype_injective

end Syzygies

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Det
