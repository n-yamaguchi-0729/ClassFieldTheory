/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceFieldPair
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceGermPrecision
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePointedRelations

/-! # Evaluation of a surface symbol by characters of the interior branches

At a boundary point the characters of the interior branches have a common
modulus when each kills the principal units of the induced branch ideal.
The tame evaluation then kills every pair with either entry congruent to one
in the local ring. The other entry can be any rational function.
-/

@[expose] public section

noncomputable section

universe u v

open Stacks.Chow IsDiscreteValuationRing

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] (J : Ideal R) {A : Type v} [AddCommGroup A]
    (χ : ∀ p : InteriorPrime J, Additive (Kappa p.val)ˣ →+ A)

/-- A single ideal of the surface induces valid congruences on all the interior branches. -/
def HasBranchModulus : Prop := ∀ p, branchPrincipal J p.val ≤ (χ p).ker

open scoped Classical in
/-- Evaluate any finitely supported family of branch functions. -/
def branchEvaluation : BranchTerms J →+ A := DirectSum.toAddMonoid χ

@[simp]
theorem branchEvaluation_putBranch (p : InteriorPrime J) (a : Additive (Kappa p.val)ˣ) :
    branchEvaluation J χ (putBranch J p a) = χ p a := by
  classical
  rw [putBranch_eq_of, branchEvaluation, DirectSum.toAddMonoid_of]

open scoped Classical in
/-- Evaluate the same characters on the local quotients. -/
def reducedEvaluation (h : HasBranchModulus J χ) : BranchQuotients J →+ A :=
  DirectSum.toAddMonoid fun p => QuotientAddGroup.lift _ (χ p) (h p)

theorem reducedEvaluation_comp (h : HasBranchModulus J χ) :
    (reducedEvaluation J χ h).comp (reduceBranches J) = branchEvaluation J χ := by
  classical
  apply DirectSum.addHom_ext
  intro p a
  rw [AddMonoidHom.comp_apply, reduceBranches, DirectSum.map_of, reducedEvaluation,
    DirectSum.toAddMonoid_of, branchEvaluation, DirectSum.toAddMonoid_of]
  rfl

theorem branchEvaluation_eq_zero (h : HasBranchModulus J χ) (b : BranchTerms J)
    (hb : ∀ p, b p ∈ branchPrincipal J p.val) : branchEvaluation J χ b = 0 := by
  rw [← reducedEvaluation_comp J χ h, AddMonoidHom.comp_apply,
    (reduceBranches_eq_zero_iff J b).mpr hb, map_zero]

variable [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

local notation "F" => FractionRing R

attribute [local instance] dvr

/-- The sum of the local branch characters on the tame residues of Milnor K₂. -/
def localCharacter : K F 2 →+ A :=
  (branchEvaluation J χ).comp ((restrictResidues J).comp (residues R))

theorem residueAt_fieldPair_unit (p : HeightOnePrime R) {π : At p} (hπ : Irreducible π)
    (x : Fˣ) (u : Rˣ) :
    residueAt p (fieldPair x (fractionUnit u.ne_zero)) =
      DVR.ord F hπ x • germ p u (Ideal.notMem_of_isUnit _ u.isUnit) := by
  obtain ⟨v, hv, he⟩ := local_fractionUnit p u.ne_zero (Ideal.notMem_of_isUnit _ u.isUnit)
  have ht := tameResidue_prepend F hπ x (fun _ : Fin 1 => v)
  rw [fieldPair_prepend, ← hv, residueAt, AddMonoidHom.comp_apply]
  exact (congrArg toUnits ht).trans (by rw [map_zsmul, toUnits_symbol, Function.comp_apply, he])

theorem residueAt_fieldPair_mem (p : HeightOnePrime R) {u : Fˣ} (hu : u ∈ DVR.principal F J)
    (x : Fˣ) : residueAt p (fieldPair x u) ∈ branchPrincipal J p := by
  obtain ⟨a, ha, he⟩ := (DVR.mem_principal F J u).mp hu
  have h : fractionUnit a.ne_zero = u := Units.ext he
  obtain ⟨π, hπ⟩ := exists_irreducible (At p)
  rw [← h, residueAt_fieldPair_unit p hπ]
  exact (branchPrincipal J p).zsmul_mem (germ_mem_branchPrincipal J p a.isUnit ha) _

theorem localCharacter_principal_right (h : HasBranchModulus J χ)
    {u : Fˣ} (hu : u ∈ DVR.principal F J) (x : Fˣ) :
    localCharacter J χ (fieldPair x u) = 0 :=
  branchEvaluation_eq_zero J χ h (restrictResidues J (residues R (fieldPair x u)))
    (fun p => residueAt_fieldPair_mem J p.val hu x)

theorem localCharacter_principal_left (h : HasBranchModulus J χ)
    {u : Fˣ} (hu : u ∈ DVR.principal F J) (x : Fˣ) :
    localCharacter J χ (fieldPair u x) = 0 := by
  rw [fieldPair_swap, map_neg, localCharacter_principal_right J χ h hu, neg_zero]

end AlgebraicGeometry.RingMilnor.Surface
