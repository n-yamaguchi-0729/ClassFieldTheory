/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenLift

/-! # Reduction to one regular flag in the surface Gersten complex

Modulo tame residues, every finitely supported family of Milnor classes
can be moved to the regular parameter divisor. Induct on the ideals
of intersection with this divisor using the ascending chain condition.
-/

@[expose] public section

noncomputable section

universe u

open Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten

variable {R : Type u} [CommRing R] {n : ℕ}

theorem mem_of_single_mem (H : AddSubgroup (Residues R n)) (z : Residues R n)
    (hz : ∀ q, z q ≠ 0 → single q n (z q) ∈ H) : z ∈ H := by
  classical
  have he : ∑ q ∈ z.support, single q n (z q) = z := DFinsupp.sum_single
  rw [← he]
  exact AddSubgroup.sum_mem _ fun q hq => hz q (DFinsupp.mem_support_iff.mp hq)

theorem single_mem_of_symbol_mem (H : AddSubgroup (Residues R n)) (p : HeightOnePrime R)
    (hp : ∀ a, single p n (symbol a) ∈ H) (z : K (Kappa p) (n + 1)) : single p n z ∈ H := by
  let T := H.comap (single p n)
  have he : QuotientAddGroup.mk' T = 0 := by
    apply hom_ext
    exact fun a => (QuotientAddGroup.eq_zero_iff _).mpr (hp a)
  exact (QuotientAddGroup.eq_zero_iff (N := T) z).mp (DFunLike.congr_fun he z)

variable [IsDomain R] [IsNoetherianRing R] [IsLocalRing R] [UniqueFactorizationMonoid R]
    (f : ParameterFlag R) (hdim : ringKrullDim R = 2)

include hdim in
theorem residues_sup_single (n : ℕ) :
    (residues R n).range ⊔ (single f.branch n).range = ⊤ := by
  let H := (residues R n).range ⊔ (single f.branch n).range
  have ht (b) : single f.branch n b ∈ H := AddSubgroup.mem_sup_right ⟨b, rfl⟩
  have h (I : Ideal R) : ∀ p : HeightOnePrime R, intersection f p = I →
      ∀ a, single p n a ∈ H := by
    have wf : @WellFounded (Ideal R) (· > ·) := wellFounded_gt
    induction I using wf.induction with
    | h I ih =>
      intro p ep
      by_cases hp : p = f.branch
      · subst p
        exact ht
      apply single_mem_of_symbol_mem H p
      intro a
      obtain ⟨z, he, hz⟩ := exists_earlier_symbol f hdim p hp a
      have hm : residues R n z - single p n (symbol a) ∈ H := by
        apply mem_of_single_mem
        intro q hq
        have hne : p ≠ q := by
          rintro rfl
          exact hq (by rw [DFinsupp.sub_apply, he, single_apply, sub_self])
        have hq' : Earlier f q p := by
          by_contra hn
          exact hq (by rw [DFinsupp.sub_apply, hz q hne.symm hn,
            single_apply_ne hne, sub_zero])
        rcases hq' with hq' | hq'
        · subst q
          exact ht _
        · exact ih _ (ep ▸ hq') q rfl _
      have hres : residues R n z ∈ H := AddSubgroup.mem_sup_left ⟨z, rfl⟩
      simpa only [sub_sub_cancel] using H.sub_mem hres hm
  exact top_unique fun z _ => mem_of_single_mem H z fun q _ => h _ q rfl _

include hdim in
/-- Every family is the sum of a tame boundary and one class on the regular branch. -/
theorem exists_residues_add_single (z : Residues R n) :
    ∃ (a : K (FractionRing R) (n + 2)) (b : K (Kappa f.branch) (n + 1)),
      residues R n a + single f.branch n b = z := by
  have hz : z ∈ (residues R n).range ⊔ (single f.branch n).range :=
    (residues_sup_single f hdim n).symm ▸ AddSubgroup.mem_top _
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, h⟩ := AddSubgroup.mem_sup.mp hz
  exact ⟨a, b, h⟩

end AlgebraicGeometry.RingMilnor.Surface.Gersten
