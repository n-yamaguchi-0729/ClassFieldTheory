/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenOne
public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenExact
public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormPair

/-! # Gersten exactness for a surface with finite residue field -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [IsDomain R] [IsNagataRing R] [UniqueFactorizationMonoid R]
    (hdim : ringKrullDim R = 2) (n : ℕ)

/-- The second differential annihilates the first in weights two and three.
For a finite residue field the higher target Milnor groups themselves vanish. -/
theorem boundary_residues_of_low_or_finite (h : n ≤ 1 ∨ Finite (ResidueField R))
    (a : K (FractionRing R) (n + 2)) :
    boundary hdim n (residues R n a) = 0 := by
  match n with
  | 0 => exact boundary_residues_zero hdim a
  | 1 => exact boundary_residues_one hdim a
  | n + 2 =>
    have : Finite (ResidueField R) := h.resolve_left (by omega)
    exact boundary_residues_finite hdim a

theorem boundary_residues_of_finite [Finite (ResidueField R)]
    (a : K (FractionRing R) (n + 2)) :
    boundary hdim n (residues R n a) = 0 :=
  boundary_residues_of_low_or_finite hdim n (.inr inferInstance) a

variable (f : ParameterFlag R)

include f in
theorem exact_of_low_or_finite (h : n ≤ 1 ∨ Finite (ResidueField R)) :
    Function.Exact (residues R n) (boundary hdim n) :=
  exact_of_regular f hdim n (boundary hdim n) (boundary_residues_of_low_or_finite hdim n h)
    (boundary_single_parameterFlag hdim f)

include f in
theorem exact_of_finite [Finite (ResidueField R)] :
    Function.Exact (residues R n) (boundary hdim n) :=
  exact_of_low_or_finite hdim n f (.inr inferInstance)

/-- The second boundary induces a canonical isomorphism on classes.
The inverse can be computed on any regular flag. -/
def closedEquiv (h : n ≤ 1 ∨ Finite (ResidueField R)) :
    Classes R n ≃+ K (ResidueField R) n :=
  classesEquiv f hdim n (boundary hdim n) (boundary_residues_of_low_or_finite hdim n h)
    (boundary_single_parameterFlag hdim f)

@[simp]
theorem closedEquiv_mk (h : n ≤ 1 ∨ Finite (ResidueField R)) (z : Residues R n) :
    closedEquiv hdim n f h (QuotientAddGroup.mk z) = boundary hdim n z := rfl

theorem closedEquiv_symm (h : n ≤ 1 ∨ Finite (ResidueField R)) (a : K (ResidueField R) n) :
    (closedEquiv hdim n f h).symm a = flagClass f n a :=
  classesEquiv_symm f hdim n _ (boundary_residues_of_low_or_finite hdim n h)
    (boundary_single_parameterFlag hdim f) a

theorem closedEquiv_independent (h : n ≤ 1 ∨ Finite (ResidueField R)) (g : ParameterFlag R) :
    closedEquiv hdim n f h = closedEquiv hdim n g h := by
  refine AddEquiv.ext fun z => ?_
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective (residues R n).range z
  rfl

end AlgebraicGeometry.RingMilnor.Surface.Gersten
