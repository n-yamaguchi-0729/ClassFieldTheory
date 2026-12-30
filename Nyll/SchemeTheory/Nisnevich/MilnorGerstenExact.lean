/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenFlag

/-! # The middle exactness criterion for a surface in arbitrary weight

A second differential is uniquely determined by the complex condition
and its restriction to one regular branch. These conditions also imply
exactness, surjectivity and the identification of the cokernel with
the Milnor group of the closed point.
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [UniqueFactorizationMonoid R] (f : ParameterFlag R) (hdim : ringKrullDim R = 2)
    (n : ℕ) (d : Residues R n →+ K (ResidueField R) n)
    (hd : ∀ a, d (residues R n a) = 0)
    (hf : ∀ b, d (single f.branch n b) = regularBoundary f n b)

omit [UniqueFactorizationMonoid R] in
include hf in
theorem surjective_of_regular : Function.Surjective d := by
  intro a
  obtain ⟨b, rfl⟩ := regularBoundary_surjective f n a
  exact ⟨_, hf b⟩

include hdim hd hf in
theorem unique_of_regular (e : Residues R n →+ K (ResidueField R) n)
    (he : ∀ a, e (residues R n a) = 0)
    (he' : ∀ b, e (single f.branch n b) = regularBoundary f n b) : d = e := by
  apply AddMonoidHom.ext
  intro z
  obtain ⟨a, b, rfl⟩ := exists_residues_add_single f hdim z
  rw [map_add, map_add, hd, he, hf, he']

include hdim hd hf in
theorem exact_of_regular : Function.Exact (residues R n) d := by
  intro z
  constructor
  · intro hz
    obtain ⟨a, b, rfl⟩ := exists_residues_add_single f hdim z
    rw [map_add, hd, zero_add, hf] at hz
    exact (residues R n).range.add_mem ⟨a, rfl⟩ (single_mem_of_regularBoundary_eq_zero f n hz)
  · rintro ⟨a, rfl⟩
    exact hd a

include hdim hd hf in
theorem range_eq_ker_of_regular : (residues R n).range = d.ker :=
  SetLike.ext fun z => (exact_of_regular f hdim n d hd hf z).symm

/-- The cokernel isomorphism induced by a differential with the correct
residue on a single regular flag. -/
def classesEquiv : Classes R n ≃+ K (ResidueField R) n :=
  QuotientAddGroup.liftEquiv (residues R n).range (surjective_of_regular f n d hf)
    (range_eq_ker_of_regular f hdim n d hd hf)

@[simp]
theorem classesEquiv_mk (z : Residues R n) :
    classesEquiv f hdim n d hd hf (QuotientAddGroup.mk z) = d z := rfl

theorem classesEquiv_symm (z : K (ResidueField R) n) :
    (classesEquiv f hdim n d hd hf).symm z = flagClass f n z := by
  obtain ⟨b, rfl⟩ := regularBoundary_surjective f n z
  apply (classesEquiv f hdim n d hd hf).injective
  rw [AddEquiv.apply_symm_apply, flagClass_regularBoundary, classesEquiv_mk, hf]

include hdim hd hf in
theorem flagClass_bijective : Function.Bijective (flagClass f n) := by
  have he : (classesEquiv f hdim n d hd hf).symm.toAddMonoidHom = flagClass f n :=
    AddMonoidHom.ext (classesEquiv_symm f hdim n d hd hf)
  rw [← he]
  exact (classesEquiv f hdim n d hd hf).symm.bijective

end AlgebraicGeometry.RingMilnor.Surface.Gersten
