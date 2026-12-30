/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSemilocalContinuity

/-! # A uniform depth for semilocal Milnor symbols

The value group of each valuation is cyclic. Weak approximation gives a finite
list of independent uniformizers. It suffices to control those and the units.
-/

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

variable (I : ∀ i, Ideal (A i)) (hI : ∀ i, I i ≠ ⊥)
    {C : Type w} [AddCommGroup C] (φ : K F 2 →+ C)

include hA in
/-- Generators modulo the subgroup of elements that are units at every place. -/
theorem exists_independent_uniformizers :
    ∃ g : ι → Fˣ, ∀ H : Subgroup Fˣ, (∀ i, g i ∈ H) →
      (∀ t, (∀ i, t ∈ principal F (⊤ : Ideal (A i))) → t ∈ H) → ∀ v, v ∈ H := by
  classical
  let := Fintype.ofFinite ι
  choose π hπ using fun i => IsDiscreteValuationRing.exists_irreducible (A i)
  let P (i : ι) := uniformizer F (hπ i)
  let a (i j : ι) := if i = j then P j else 1
  choose g hg using fun i => exists_forall_div_mem_principal A F hA
    (fun _ => ⊤) (fun _ => top_ne_bot) (a i)
  refine ⟨g, fun H hG hU v => ?_⟩
  choose e he using fun i => assemble_surjective F (hπ i) v
  let n (i : ι) := (e i).2.toAdd
  let t := ∏ i, g i ^ n i
  have ht : t ∈ H := H.prod_mem fun i _ => H.zpow_mem (hG i) _
  suffices v / t ∈ H from (div_mul_cancel v t) ▸ H.mul_mem this ht
  apply hU
  intro j
  let V := principal F (⊤ : Ideal (A j))
  have he' : unitInField (A j) F (e j).1 * P j ^ n j = v := he j
  have hv : v / P j ^ n j ∈ V := by
    rw [← he', mul_div_cancel_right]
    exact (mem_principal _ _ _).mpr ⟨_, Submodule.mem_top, rfl⟩
  have hprod : (∏ i, (g i / a i j) ^ n i) ∈ V :=
    V.prod_mem fun i _ => V.zpow_mem (hg i j) _
  have heq : (∏ i, a i j ^ n i) = P j ^ n j := by
    rw [Finset.prod_eq_single_of_mem j (Finset.mem_univ j)]
    · rw [show a j j = P j from ite_eq_left rfl]
    · intro i _ hij
      rw [show a i j = 1 from ite_eq_right hij, one_zpow]
  simp only [div_zpow, Finset.prod_div_distrib, heq] at hprod
  have he'' : v / P j ^ n j / (t / P j ^ n j) ∈ V := V.div_mem hv hprod
  rwa [div_div_div_cancel_right] at he''

/-- The annihilator of a single symbol entry. -/
def pairAnnihilator (u : Fˣ) : Subgroup Fˣ where
  carrier := {v | φ (fieldPair u v) = 0}
  one_mem' := by rw [Set.mem_ofPred_eq, fieldPair_one_right, map_zero]
  mul_mem' := by
    intro a b ha hb
    rw [Set.mem_ofPred_eq, fieldPair_mul_right, map_add, ha, hb, zero_add]
  inv_mem' := by
    intro a ha
    rw [Set.mem_ofPred_eq, inv_eq_one_div, fieldPair_div_right, fieldPair_one_right,
      map_sub, map_zero, ha, sub_zero]

variable (hφ : ∀ u v : Fˣ, (∀ i, u ∈ principal F (I i)) →
      (∀ i, v ∈ principal F (⊤ : Ideal (A i))) → φ (fieldPair u v) = 0)

include hA hI hφ in
/-- Uniform vanishing with no restriction on the other entry. -/
theorem exists_uniform_symbol_depth :
    ∃ J : ∀ i, Ideal (A i), (∀ i, J i ≠ ⊥) ∧ (∀ i, J i ≤ I i) ∧
      ∀ u v : Fˣ, (∀ i, u ∈ principal F (J i)) → φ (fieldPair u v) = 0 := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨g, hg⟩ := exists_independent_uniformizers A F hA
  choose L hL _ h using fun j => exists_fixed_depth A F hA I hI φ hφ (g j)
  let J (i : ι) := I i * ∏ j, L j i
  have hle (i : ι) : J i ≤ I i := Ideal.mul_le_left
  have hl (i j : ι) : J i ≤ L j i :=
    Ideal.mul_le_right.trans (Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ j)))
  refine ⟨J, fun i => ?_, hle, fun u v hu => ?_⟩
  · exact Ideal.mul_eq_bot.not.mpr (not_or.mpr
      ⟨hI i, Finset.prod_ne_zero_iff.mpr (fun j _ => hL j i)⟩)
  exact hg (pairAnnihilator F φ u) (fun j =>
    h j u fun i => principal_mono F (hl i j) (hu i))
      (fun t ht => hφ u t (fun i => principal_mono F (hle i) (hu i)) ht) v

end AlgebraicGeometry.RingMilnor.DVR
