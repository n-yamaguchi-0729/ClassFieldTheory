/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupBirational
public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormZero

/-! # Dominating valuation rings and extensions to a normalization -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow Polynomial

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

omit [IsNoetherianRing R] in
/-- A local birational extension of a valuation ring inside a domain is surjective. -/
theorem surjective_of_clears [ValuationRing R] {V : Type u} [CommRing V] [IsDomain V]
    {f : R →+* V} [IsLocalHom f] (h : Clears f ⊥) : Function.Surjective f := by
  intro b
  obtain ⟨x, y, hy, e⟩ := h b
  change f y ≠ 0 at hy
  rcases ValuationRing.dvd_total y x with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [map_mul] at e
    exact ⟨t, (mul_left_cancel₀ hy e).symm⟩
  · rw [map_mul] at hy e
    have ht : f t * b = 1 := by
      apply mul_left_cancel₀ (left_ne_zero_of_mul hy)
      rw [← mul_assoc, e, mul_one]
    obtain ⟨u, rfl⟩ := isUnit_of_map_unit f t
      ⟨⟨f t, b, ht, (mul_comm _ _).trans ht⟩, rfl⟩
    exact ⟨↑(u⁻¹), by
      apply mul_left_cancel₀ (right_ne_zero_of_mul hy)
      rw [← map_mul, Units.mul_inv, map_one, ht]⟩

variable {F V B : Type u} [Field F] [Algebra R F] [IsFractionRing R F]
    [CommRing V] [IsDomain V] [CommRing B]

omit [IsDomain R] [IsNoetherianRing R] in
theorem clears_eq {g : R →+* B} {e f : B →+* V} (h : Clears g ⊥)
    (hd : ∀ r, g r ≠ 0 → e (g r) ≠ 0) (he : ∀ r, e (g r) = f (g r)) :
    e = f := by
  refine RingHom.ext fun b => ?_
  obtain ⟨x, y, hy, hxy⟩ := h b
  apply mul_left_cancel₀ (hd y hy)
  rw [← map_mul, hxy, he, he, ← map_mul, hxy]

omit [IsDomain R] [IsNoetherianRing R] [IsDomain V] in
theorem clears_extension {g : R →+* V} {f : R →+* B} {e : B →+* V}
    (h : Clears g ⊥) (he : ∀ r, e (f r) = g r) : Clears e ⊥ := by
  intro b
  obtain ⟨x, y, hy, hxy⟩ := h b
  exact ⟨f x, f y, by rw [he]; exact hy, by rw [he, he, hxy]⟩

omit [IsNoetherianRing R] in
include F in
theorem clears_of_fraction [Algebra R B] [Algebra B F] [IsScalarTower R B F]
    [IsFractionRing B F] [IsDomain B] : Clears (algebraMap R B) ⊥ := by
  intro b
  obtain ⟨⟨x, y⟩, h⟩ := IsLocalization.surj (nonZeroDivisors R) (algebraMap B F b)
  refine ⟨x, y, ?_, ?_⟩
  · intro e
    change algebraMap R B y = 0 at e
    have h0 : algebraMap R F y = 0 := by
      rw [IsScalarTower.algebraMap_apply R B F, e, map_zero]
    exact (mem_nonZeroDivisors_iff_ne_zero.mp y.property)
      ((IsFractionRing.injective R F) (h0.trans (map_zero _).symm))
  · apply IsFractionRing.injective B F
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, mul_comm]
    exact h

variable (F)

omit [IsDomain R] [IsNoetherianRing R] in
/-- A map to a normal domain, injective on the base, extends to the normalization. -/
theorem exists_normalization_map [IsIntegrallyClosed V] (g : R →+* V)
    (hg : Function.Injective g) :
    ∃ f : integralClosure R F →+* V, Function.Injective f ∧
      ∀ r, f (algebraMap R (integralClosure R F) r) = g r := by
  let j := IsFractionRing.map (K := F) (L := FractionRing V) hg
  have e : (algebraMap V (FractionRing V)).comp g = j.comp (algebraMap R F) :=
    RingHom.ext fun r => by
      change algebraMap V (FractionRing V) (g r) = j (algebraMap R F r)
      symm
      exact IsLocalization.map_eq _ _
  have hh (a : integralClosure R F) :
      ∃ b : V, algebraMap V (FractionRing V) b = j a.val :=
    IsIntegrallyClosed.isIntegral_iff.mp (IsIntegral.map_of_comp_eq g j e a.property)
  choose f hf using hh
  have hi := IsFractionRing.injective V (FractionRing V)
  let u : integralClosure R F →+* V :=
    { toFun := f
      map_zero' := hi (by rw [hf, map_zero]; exact map_zero _)
      map_one' := hi (by rw [hf, map_one]; exact map_one _)
      map_add' := fun a b => hi (by rw [hf, map_add, hf, hf]; exact map_add _ _ _)
      map_mul' := fun a b => hi (by rw [hf, map_mul, hf, hf]; exact map_mul _ _ _) }
  refine ⟨u, ?_, fun r => hi ((hf _).trans (DFunLike.congr_fun e r).symm)⟩
  intro a b h
  exact Subtype.ext (j.injective ((hf a).symm.trans
    ((congrArg (algebraMap V (FractionRing V)) h).trans (hf b))))

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup
