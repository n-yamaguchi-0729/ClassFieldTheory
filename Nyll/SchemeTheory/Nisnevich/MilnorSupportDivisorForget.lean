/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.DivisorResidue
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportDivisorChange

/-! # From the relative divisor class to the tame residue

Forgetting the modulus sends the quotient symbol to the ordinary
tame residue. Away from the modulus it is an isomorphism. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open CategoryTheory.Sheaf.Support TopologicalSpace Order RingMilnor

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} [IsIntegral X] {U : X.Opens} {d : ℕ}
    (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support)

local notation "η" => genericPoint X
local notation "𝓖" k:max => relative (symbolsFunctor (k + 1)) I

variable (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)] {n : ℕ}

local notation "ι" k:max => kernel.ι (reduce (symbolsFunctor k) I)

theorem stalkCongruence_le_stalkResidue_ker (n : ℕ) :
    stalkCongruence I x (n + 1) ≤ (stalkResidue x n).ker := by
  rintro a ⟨b, _, hb⟩
  exact (stalkResidue_eq_zero_iff x n a).mpr ⟨b, hb⟩

/-- Tame residue on rational classes modulo the relative integral subgroup. -/
def modulusResidue (n : ℕ) :
    (K X.functionField (n + 1) ⧸ stalkCongruence I x (n + 1)) →+
      K (X.residueField x) n :=
  QuotientAddGroup.lift _ (stalkResidue x n) (stalkCongruence_le_stalkResidue_ker I x n)

theorem modulusResidue_apply (a : K X.functionField (n + 1)) :
    modulusResidue I x n (modulusSymbol I x (n + 1) a) = stalkResidue x n a := rfl

theorem modulusResidue_surjective (n : ℕ) : Function.Surjective (modulusResidue I x n) := by
  intro a
  obtain ⟨b, rfl⟩ := stalkResidue_surjective x n a
  exact ⟨_, modulusResidue_apply I x b⟩

variable [NoetherianSpace X]

theorem codimOneRelative_forget (a : K X.functionField (n + 1)) :
    pointMap (ι (n + 1)) x 1 (codimOneRelative I hi x (n + 1) a) =
      codimOneMilnor x n a := by
  change pointMap _ x 1 (codimOneBoundary _ x ((milnorGenericRelativeEquiv I hi _).symm a)) = _
  rw [codimOneBoundary_natural]
  have h : pointMap (ι (n + 1)) (η) 0 ((milnorGenericRelativeEquiv I hi _).symm a) =
      (milnorGenericEquiv X _).symm a :=
    (milnorGenericEquiv X _).eq_symm_apply.mpr
      ((milnorGenericRelativeEquiv I hi _).apply_symm_apply a)
  rw [h]
  rfl

variable [IsLocallyNoetherian X] [IsNormal X]

theorem codimOneRelativeEquiv_forget (hx : x ∈ I.support)
    (a : PointH (𝓖 n) x 1) :
    modulusResidue I x n (codimOneRelativeEquiv I hi x hx (Nat.succ_pos n) a) =
      codimOneResidueEquiv x n (pointMap (ι (n + 1)) x 1 a) := by
  obtain ⟨b, rfl⟩ := codimOneRelative_surjective I hi x hx (n + 1) a
  rw [codimOneRelative_forget, codimOneRelativeEquiv_apply, codimOneResidueEquiv_milnor]
  rfl

/-- Tame residue on the interior for a relative sheaf. -/
def codimOneInteriorEquiv (hx : x ∉ I.support) (n : ℕ) :
    PointH (𝓖 n) x 1 ≃+ K (X.residueField x) n :=
  (milnorPointInclusionEquiv I x hx (n + 1) 1).trans (codimOneResidueEquiv x n)

theorem codimOneInteriorEquiv_apply (hx : x ∉ I.support) (a : K X.functionField (n + 1)) :
    codimOneInteriorEquiv I x hx n (codimOneRelative I hi x (n + 1) a) =
      stalkResidue x n a := by
  rw [codimOneInteriorEquiv, AddEquiv.trans_apply, milnorPointInclusionEquiv_apply,
    codimOneRelative_forget, codimOneResidueEquiv_milnor]

theorem codimOneInteriorEquiv_boundary (hx : x ∉ I.support) (a : PointH (𝓖 n) (η) 0) :
    codimOneInteriorEquiv I x hx n (codimOneBoundary (𝓖 n) x a) =
      stalkResidue x n (milnorGenericRelativeEquiv I hi (n + 1) a) := by
  rw [← codimOneInteriorEquiv_apply I hi x hx, codimOneRelative,
    AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]

theorem codimOneRelative_surjective_all (n : ℕ) :
    Function.Surjective (codimOneRelative I hi x (n + 1)) := by
  by_cases hx : x ∈ I.support
  · exact codimOneRelative_surjective I hi x hx (n + 1)
  intro a
  let e := codimOneInteriorEquiv I x hx n
  obtain ⟨b, hb⟩ := stalkResidue_surjective x n (e a)
  exact ⟨b, e.injective ((codimOneInteriorEquiv_apply I hi x hx b).trans hb)⟩

theorem codimOneRelative_ker_all (n : ℕ) :
    (codimOneRelative I hi x (n + 1)).ker = stalkCongruence I x (n + 1) := by
  by_cases hx : x ∈ I.support
  · exact codimOneRelative_ker I hi x hx (Nat.succ_pos n)
  apply AddSubgroup.ext
  intro a
  let e := codimOneInteriorEquiv I x hx n
  rw [AddMonoidHom.mem_ker, ← map_eq_zero_iff e e.injective,
    show e = codimOneInteriorEquiv I x hx n from rfl,
    codimOneInteriorEquiv_apply, stalkResidue_eq_zero_iff, stalkCongruence,
    I.stalkIdeal_eq_top_of_notMem_support hx, fractionCongruence_top _ _ (Nat.succ_pos n)]
  rfl

include hi in
theorem codimOne_forget_surjective (n : ℕ) :
    Function.Surjective (pointMap (ι (n + 1)) x 1) := by
  intro a
  obtain ⟨b, rfl⟩ := codimOneMilnor_surjective x n a
  exact ⟨_, codimOneRelative_forget I hi x b⟩

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
