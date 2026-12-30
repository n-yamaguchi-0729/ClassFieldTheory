/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenRatio

/-! # The modules of pairwise intersections in a triple of divisors -/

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

/-- The quotient by a pair of elements, with finite length. -/
structure Slice {R : Type u} [CommRing R] (x y : R)
    (M : Type u) [AddCommGroup M] [Module R M] where
  /-- Quotient map. -/
  q : R →ₗ[R] M
  /-- Each class has a representative in the ring. -/
  surj : Function.Surjective q
  /-- The defining relation. -/
  vanishes : ∀ a, q a = 0 ↔ ∃ u v, a = x * u + y * v
  /-- The intersection is supported at the closed point. -/
  finite : IsFiniteLength R M

/-- The quotient common to the three pairwise intersections. -/
structure Center {R : Type u} [CommRing R] (x y z : R)
    (C : Type u) [AddCommGroup C] [Module R C] where
  /-- Quotient map. -/
  q : R →ₗ[R] C
  /-- Each class has a representative in the ring. -/
  surj : Function.Surjective q
  /-- The defining relation. -/
  vanishes : ∀ a, q a = 0 ↔ ∃ u v w, a = x * u + y * v + z * w

variable {x y z : R} {M N P C : Type u} [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup P] [Module R P]
    [AddCommGroup C] [Module R C]

/-- Cyclic permutation of the presentation of the center. -/
def Center.rotate (D : Center x y z C) : Center y z x C where
  q := D.q
  surj := D.surj
  vanishes := by
    intro a
    rw [D.vanishes]
    constructor
    · rintro ⟨u, v, w, rfl⟩
      exact ⟨v, w, u, by ac_rfl⟩
    · rintro ⟨v, w, u, rfl⟩
      exact ⟨u, v, w, by ac_rfl⟩

omit [IsLocalRing R] in
theorem exists_center (x y z : R) :
    ∃ (C : Type u) (_ : AddCommGroup C) (_ : Module R C), Nonempty (Center x y z C) := by
  let f : (R × R × R) →ₗ[R] R :=
    { toFun := fun a => x * a.1 + y * a.2.1 + z * a.2.2
      map_add' := by intro a b; simp only [Prod.fst_add, Prod.snd_add]; ring
      map_smul' := by
        intro t a
        simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]
        ring }
  refine ⟨R ⧸ f.range, inferInstance, inferInstance, ⟨⟨f.range.mkQ, f.range.mkQ_surjective,
    fun a => ?_⟩⟩⟩
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨fun ⟨⟨u, v, w⟩, h⟩ => ⟨u, v, w, h.symm⟩, fun ⟨u, v, w, h⟩ => ⟨⟨u, v, w⟩, h.symm⟩⟩

namespace Slice

variable (X : Slice x y M)

/-- Exchange the two generators. -/
def swap : Slice y x M where
  q := X.q
  surj := X.surj
  finite := X.finite
  vanishes := fun a => (X.vanishes a).trans
    ⟨fun ⟨u, v, h⟩ => ⟨v, u, h.trans (add_comm _ _)⟩,
      fun ⟨v, u, h⟩ => ⟨u, v, h.trans (add_comm _ _)⟩⟩

/-- The universal map of the quotient. -/
def desc (g : R →ₗ[R] N) (h : ∀ a, X.q a = 0 → g a = 0) : M →ₗ[R] N :=
  (X.q.ker.liftQ g (fun a ha => h a ha)).comp
    (X.q.quotKerEquivOfSurjective X.surj).symm.toLinearMap

omit [IsLocalRing R] in
theorem desc_q (g : R →ₗ[R] N) (h : ∀ a, X.q a = 0 → g a = 0) (a : R) :
    X.desc g h (X.q a) = g a := by
  unfold desc
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

omit [IsLocalRing R] in
theorem ext {f g : M →ₗ[R] N} (h : ∀ a, f (X.q a) = g (X.q a)) : f = g := by
  refine LinearMap.ext fun b => ?_
  obtain ⟨a, rfl⟩ := X.surj b
  exact h a

omit [IsLocalRing R] in
theorem q_mul (a b : R) : X.q (a * b) = a • X.q b := map_smul X.q a b

variable (D : Center z x y C)

/-- Projection from a pairwise intersection to the triple intersection. -/
def toCenter : M →ₗ[R] C :=
  X.desc D.q fun a h => by
    obtain ⟨u, v, rfl⟩ := (X.vanishes a).mp h
    exact (D.vanishes _).mpr ⟨0, u, v, by rw [mul_zero, zero_add]⟩

omit [IsLocalRing R] in
theorem toCenter_q (a : R) : X.toCenter D (X.q a) = D.q a := X.desc_q _ _ _

omit [IsLocalRing R] in
theorem toCenter_surjective : Function.Surjective (X.toCenter D) := by
  intro c
  obtain ⟨a, rfl⟩ := D.surj c
  exact ⟨X.q a, X.toCenter_q D a⟩

/-- The image of multiplication by the remaining equation. -/
abbrev Image (M : Type u) [AddCommGroup M] [Module R M] (z : R) :=
  LinearMap.range (LinearMap.lsmul R M z)

/-- Cokernel sequence of multiplication by the remaining equation. -/
def coker : Seq R (Image M z) M C where
  i := (Image M z).subtype
  p := X.toCenter D
  inj := (Image M z).subtype_injective
  surj := X.toCenter_surjective D
  ex := by
    intro m
    obtain ⟨a, rfl⟩ := X.surj m
    rw [X.toCenter_q, D.vanishes, Set.mem_range, ← LinearMap.mem_range,
      Submodule.range_subtype]
    constructor
    · rintro ⟨u, v, w, rfl⟩
      refine ⟨X.q u, ?_⟩
      change z • X.q u = _
      rw [← X.q_mul, add_assoc, map_add,
        (X.vanishes _).mpr ⟨v, w, rfl⟩, add_zero]
    · rintro ⟨b, hb⟩
      obtain ⟨u, rfl⟩ := X.surj b
      change z • X.q u = X.q a at hb
      rw [← X.q_mul] at hb
      obtain ⟨v, w, hv⟩ := (X.vanishes (a - z * u)).mp (by rw [map_sub, hb, sub_self])
      exact ⟨u, v, w, by rw [add_assoc, ← hv]; abel⟩
  left := X.finite.of_injective (Image M z).subtype_injective
  mid := X.finite
  right := X.finite.of_surjective (X.toCenter_surjective D)

end Slice

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Det
