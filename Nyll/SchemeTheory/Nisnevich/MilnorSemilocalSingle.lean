/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSemilocalRectangle

/-! # Localization of a semilocal symbol at one valuation -/

@[expose] public section

noncomputable section

universe u v w

open IsLocalRing

namespace AlgebraicGeometry.RingMilnor.DVR

open Surface

variable {ι : Type v} [Finite ι] (A : ι → Type u) (F : Type u)
    [∀ i, CommRing (A i)] [∀ i, IsDomain (A i)] [∀ i, IsDiscreteValuationRing (A i)]
    [Field F] [∀ i, Algebra (A i) F] [∀ i, IsFractionRing (A i) F]
    (hA : Pairwise fun i j =>
      ¬ (fractionDVF (A i) F).valuation.IsEquiv (fractionDVF (A j) F).valuation)

variable (J : ∀ i, Ideal (A i)) (hJ : ∀ i, J i ≠ ⊥)
    {C : Type w} [AddCommGroup C] (φ : K F 2 →+ C)
    (hφ : ∀ u v : Fˣ, (∀ i, u ∈ principal F (J i)) → φ (fieldPair u v) = 0)

include hA hJ in
theorem exists_single_lift (i : ι) :
    ∃ l : Fˣ → Fˣ, (∀ x, l x / x ∈ principal F (J i)) ∧
      ∀ x, ∀ j, j ≠ i → l x ∈ principal F (J j) := by
  classical
  choose l hl using fun x : Fˣ =>
    exists_forall_div_mem_principal A F hA J hJ (fun j => if j = i then x else 1)
  refine ⟨l, fun x => ?_, fun x j hj => ?_⟩
  · have h := hl x i
    rwa [ite_eq_left rfl] at h
  · simpa only [ite_eq_right hj, div_one] using hl x j

variable (i : ι) (l : Fˣ → Fˣ)
    (hl : ∀ x, l x / x ∈ principal F (J i))
    (ho : ∀ x, ∀ j, j ≠ i → l x ∈ principal F (J j))

include hA hJ hφ hl ho in
/-- The second entry can be changed arbitrarily away from the distinguished place. -/
theorem single_pair_eq (x y : Fˣ) {z : Fˣ} (hz : z / y ∈ principal F (J i)) :
    φ (fieldPair (l x) (l y)) = φ (fieldPair (l x) z) := by
  have hd (j : ι) : l x ∈ principal F (J j) ∨ l y / z ∈ principal F (J j) := by
    by_cases he : j = i
    · subst j
      right
      simpa only [div_div_div_cancel_right] using (principal F (J i)).div_mem (hl y) hz
    exact .inl (ho x j he)
  have h := symbol_zero_of_disjoint A F hA J hJ φ hφ _ _ hd
  rwa [fieldPair_div_right, map_sub, sub_eq_zero] at h

include hA hJ hφ hl ho in
/-- A Steinberg relation in just one coordinate is respected by the symbol. -/
theorem single_pair_steinberg (x y : Fˣ) (hxy : (x : F) + y = 1) :
    φ (fieldPair (l x) (l y)) = 0 := by
  have aux (j : ι) : ∃ a b : Fˣ, (a : F) + b = 1 ∧
      l x / a ∈ principal F (J j) ∧ (j = i → b = y) := by
    by_cases he : j = i
    · subst j
      exact ⟨x, y, hxy, hl x, fun _ => rfl⟩
    obtain ⟨d, hd⟩ := exists_small_multiple (A j) F (J j) (hJ j) 1
    obtain ⟨a, ha, ha'⟩ := (hd d (by rw [div_self']; exact Subgroup.one_mem _)).1
    exact ⟨a, d, ha, (principal F _).div_mem (ho x j he) ha', fun h => (he h).elim⟩
  choose a b he ha hb using aux
  obtain ⟨z, hz⟩ := exists_forall_div_mem_principal A F hA J hJ b
  rw [single_pair_eq A F hA J hJ φ hφ i l hl ho x y (z := z)
    (by rw [← hb i rfl]; exact hz i)]
  exact symbol_zero_of_near_steinberg A F hA J hJ φ hφ _ _
    fun j => ⟨a j, b j, he j, ha j, hz j⟩

omit [Finite ι] [∀ i, IsDomain (A i)] [∀ i, IsDiscreteValuationRing (A i)]
    [∀ i, IsFractionRing (A i) F] in
include hl ho in
theorem single_lift_mul (x y : Fˣ) (j : ι) : l (x * y) / (l x * l y) ∈ principal F (J j) := by
  by_cases he : j = i
  · subst j
    have h := (principal F _).div_mem (hl (x * y)) ((principal F _).mul_mem (hl x) (hl y))
    rwa [div_mul_div_comm, div_div_div_cancel_right] at h
  exact (principal F _).div_mem (ho _ _ he)
    ((principal F _).mul_mem (ho x j he) (ho y j he))

include hA hJ hφ hl ho in
/-- The contribution of one place extends to a homomorphism on the Milnor group. -/
theorem exists_single_character :
    ∃ ψ : K F 2 →+ C, ∀ x y : Fˣ, ψ (fieldPair x y) = φ (fieldPair (l x) (l y)) := by
  let f (a : Fin 2 → Fˣ) := φ (fieldPair (l (a 0)) (l (a 1)))
  have hm (a : Fin 2 → Fˣ) (k : Fin 2) (x y : Fˣ) :
      f (Function.update a k (x * y)) =
        f (Function.update a k x) + f (Function.update a k y) := by
    have h := single_lift_mul A F J i l hl ho x y
    have hs (z : Fˣ) (j : ι) : z / z ∈ principal F (J j) := by
      rw [div_self']
      exact Subgroup.one_mem _
    have hk : k = 0 ∨ k = 1 := by fin_cases k <;> decide
    rcases hk with rfl | rfl
    · simp only [f, Function.update_self,
        Function.update_of_ne (one_ne_zero : (1 : Fin 2) ≠ 0)]
      rw [symbol_eq_of_close A F J φ hφ h (hs _), fieldPair_mul_left, map_add]
    · simp only [f, Function.update_self,
        Function.update_of_ne (zero_ne_one : (0 : Fin 2) ≠ 1)]
      rw [symbol_eq_of_close A F J φ hφ (hs _) h, fieldPair_mul_right, map_add]
  have hs (a : Fin 2 → Fˣ) (k m : Fin 2) (h : k ≠ m) (ha : (a k : F) + a m = 1) :
      f a = 0 := by
    apply single_pair_steinberg A F hA J hJ φ hφ i l hl ho
    fin_cases k <;> fin_cases m
    · exact (h rfl).elim
    · exact ha
    · exact (add_comm _ _).trans ha
    · exact (h rfl).elim
  refine ⟨descend f hm hs (fun _ he => (zero_ne_one he).elim), fun x y => ?_⟩
  rw [fieldPair_eq, descend_symbol]
  rfl

end AlgebraicGeometry.RingMilnor.DVR
