/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenRegular

/-! # Generation of the Gersten cokernel by a regular flag

The closed-point Milnor group maps canonically to the cokernel after
a regular flag has been chosen. The map is onto in every weight, with
no need for a normalization of the other branches.
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [UniqueFactorizationMonoid R] (f : ParameterFlag R) (n : ℕ)

/-- The cokernel of the first Gersten differential in weight n + 2. -/
abbrev Classes (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] (n : ℕ) := Residues R n ⧸ (residues R n).range

theorem regularBoundary_ker_le :
    (regularBoundary f n).ker ≤
      ((QuotientAddGroup.mk' (residues R n).range).comp (single f.branch n)).ker :=
  fun _ h => (QuotientAddGroup.eq_zero_iff _).mpr (single_mem_of_regularBoundary_eq_zero f n h)

/-- A class on the regular branch determines a class of the surface,
depending only on its residue at the closed point. -/
def flagClass : K (ResidueField R) n →+ Classes R n :=
  (regularBoundary f n).liftOfSurjective (regularBoundary_surjective f n)
    ⟨_, regularBoundary_ker_le f n⟩

theorem flagClass_regularBoundary (z : K (Kappa f.branch) (n + 1)) :
    flagClass f n (regularBoundary f n z) = QuotientAddGroup.mk (single f.branch n z) :=
  let h := regularBoundary_surjective f n
  (regularBoundary f n).liftOfRightInverse_comp_apply (Function.surjInv h)
    (Function.rightInverse_surjInv h) ⟨_, regularBoundary_ker_le f n⟩ z

theorem flagClass_surjective (hdim : ringKrullDim R = 2) :
    Function.Surjective (flagClass f n) := by
  intro z
  obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨a, b, rfl⟩ := exists_residues_add_single f hdim w
  refine ⟨regularBoundary f n b, ?_⟩
  rw [flagClass_regularBoundary, QuotientAddGroup.mk_add,
    (QuotientAddGroup.eq_zero_iff (N := (residues R n).range) _).mpr ⟨a, rfl⟩, zero_add]

end AlgebraicGeometry.RingMilnor.Surface.Gersten
