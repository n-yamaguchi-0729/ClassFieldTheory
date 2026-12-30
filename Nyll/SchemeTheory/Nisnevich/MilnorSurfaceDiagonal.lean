/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceWeak

/-! # Simultaneous relative approximation in Milnor K-theory

Apply multiplicative approximation to every entry of a symbol. The
depth bound for principal units permits arbitrary fractional entries,
including uniformizers and poles. For positive degrees the constant
tuple of ones represents zero, so symbols in individual summands can
be lifted independently.
-/

@[expose] public section

noncomputable section

universe u v

open IsLocalRing

namespace AlgebraicGeometry.RingMilnor.DVR

variable {ι : Type v} (A : ι → Type u) (F : Type u) [∀ i, CommRing (A i)]
    [Field F] [∀ i, Algebra (A i) F]

/-- The diagonal map to the independent Milnor congruence quotients. -/
def diagonal (I : ∀ i, Ideal (A i)) (n : ℕ) :
    K F n →+ ∀ i, K F n ⧸ fractionCongruence F (I i) n :=
  AddMonoidHom.pi fun i => QuotientAddGroup.mk' (fractionCongruence F (I i) n)

variable [Finite ι] [∀ i, IsDomain (A i)] [∀ i, IsDiscreteValuationRing (A i)]
    [∀ i, IsFractionRing (A i) F]
    (hA : Pairwise fun i j =>
      ¬ (fractionDVF (A i) F).valuation.IsEquiv (fractionDVF (A j) F).valuation)
    (I : ∀ i, Ideal (A i)) (hI : ∀ i, I i ≠ ⊥)

include hA hI

/-- Approximate an entire tuple of symbols by one symbol. Shrinking each
ideal first also permits the unit ideal. -/
theorem exists_diagonal_symbol {n : ℕ} (a : ι → Fin n → Fˣ) :
    ∃ b : Fin n → Fˣ, ∀ i, diagonal A F I n (symbol b) i =
      QuotientAddGroup.mk' (fractionCongruence F (I i) n) (symbol (a i)) := by
  let J := fun i => maximalIdeal (A i) * I i
  have hJ : ∀ i, maximalIdeal (A i) * J i ≠ ⊥ :=
    fun i => maximal_mul_ne_bot (maximal_mul_ne_bot (hI i))
  choose b hb using fun j => exists_forall_div_mem_principal A F hA
    (fun i => maximalIdeal (A i) * J i) hJ (fun i => a i j)
  refine ⟨b, fun i => ?_⟩
  have h := quotient_symbol_eq F (J i) (maximal_mul_ne_top _) b (a i) (fun j => hb j i)
  exact QuotientAddGroup.eq_iff_sub_mem.mpr
    ((fractionCongruence_mono F n (show J i ≤ I i from Ideal.mul_le_right))
      (QuotientAddGroup.eq_iff_sub_mem.mp h))

/-- A single coordinate of arbitrary positive degree lies in the range. -/
theorem single_mem_diagonal_range [DecidableEq ι] (n : ℕ) (i : ι)
    (z : K F (n + 1) ⧸ fractionCongruence F (I i) (n + 1)) :
    Pi.single (M := fun j => K F (n + 1) ⧸ fractionCongruence F (I j) (n + 1)) i z ∈
      (diagonal A F I (n + 1)).range := by
  let D := diagonal A F I (n + 1)
  let q := QuotientAddGroup.mk' (fractionCongruence F (I i) (n + 1))
  let e : K F (n + 1) →+ ∀ j, K F (n + 1) ⧸ fractionCongruence F (I j) (n + 1) :=
    { toFun := fun a => Pi.single i (q a)
      map_zero' := by rw [map_zero, Pi.single_zero]
      map_add' := fun a b => by rw [map_add, Pi.single_add] }
  let H := D.range.comap e
  have he : QuotientAddGroup.mk' H = 0 := by
    apply hom_ext
    intro a
    apply (QuotientAddGroup.eq_zero_iff (N := H) _).mpr
    change e (symbol a) ∈ D.range
    let t : ι → Fin (n + 1) → Fˣ := fun j => if j = i then a else fun _ => 1
    obtain ⟨b, hb⟩ := exists_diagonal_symbol A F hA I hI t
    refine ⟨symbol b, ?_⟩
    funext j
    change diagonal A F I _ (symbol b) j =
      Pi.single (M := fun k => K F (n + 1) ⧸ fractionCongruence F (I k) (n + 1))
        i (q (symbol a)) j
    rw [hb]
    by_cases hj : j = i
    · subst j
      rw [Pi.single_eq_same, show t i = a from ite_eq_left rfl]
    · rw [Pi.single_eq_of_ne hj, symbol_eq_zero_of_eq_one (t j) 0
        (by rw [show t j = (fun _ => 1) from ite_eq_right hj]), map_zero]
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective _ z
  exact (QuotientAddGroup.eq_zero_iff (N := H) x).mp (DFunLike.congr_fun he x)

/-- Simultaneous approximation in all positive degrees, over any finite
family of inequivalent discrete valuation rings in the same field. -/
theorem diagonal_surjective (n : ℕ) : Function.Surjective (diagonal A F I (n + 1)) := by
  classical
  let : Fintype ι := Fintype.ofFinite _
  intro z
  apply AddMonoidHom.mem_range.mp
  rw [← Finset.univ_sum_single z]
  exact AddSubgroup.sum_mem _ (fun i _ => single_mem_diagonal_range A F hA I hI n i (z i))

end AlgebraicGeometry.RingMilnor.DVR
