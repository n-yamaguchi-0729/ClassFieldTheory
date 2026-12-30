/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceOpenCongruence
public import Nyll.SchemeTheory.Nisnevich.PunctureApproximation

/-! # The two differentials of the branch presentation on open neighbourhoods

The residue family and the simultaneous Milnor congruence are both
compatible with the field identification for an open immersion. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Order Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

open RingMilnor RingMilnor.Surface MilnorSupport

attribute [local instance] IsNormal.stalk_normal

section Coordinates

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormal X] {x : X}
    (I : X.IdealSheafData) (q : Branch x)

theorem Branch.unitOfPrime_stalkResidue (p : HeightOnePrime (X.presheaf.stalk x))
    (e : heightOnePrimeEquivCoheightOneGenerization x p = q) (a : K X.functionField 2) :
    letI := q.dvr
    q.unitOfPrime p e (stalkResidue q.val 1 a) = residueAt p (stalkFunctionEquiv x a) := by
  subst q
  exact stalkBranchEquiv_stalkResidue x p a

theorem term_restrictResidues (h : q.val ∉ I.support) (a : K X.functionField 2) :
    letI := q.dvr
    Branch.term I (restrictResidues (I.stalkIdeal x)
      (residues (X.presheaf.stalk x) (stalkFunctionEquiv x a))) q h =
        stalkResidue q.val 1 a := by
  let := q.dvr
  rw [Branch.term, AddEquiv.symm_apply_eq, restrictResidues_apply, residues_apply]
  exact (q.unitOfPrime_stalkResidue q.prime q.point_prime a).symm

end Coordinates

variable {Y Z : Scheme.{u}} [IsIntegral Y] [IsIntegral Z] [IsNoetherian Y] [IsNoetherian Z]
    [IsNormal Y] [IsNormal Z] (i : Y ⟶ Z) [IsOpenImmersion i] (y : Y) (I : Z.IdealSheafData)

local notation "L" => I.comap i
local notation "B" => IdealSheafData.stalkIdeal (I.comap i) y
local notation "J" => I.stalkIdeal (i y)
local notation "E" => symbolsEquiv (openFieldEquiv i) 2

theorem openTermsEquiv_restrictResidues (a : K Z.functionField 2) :
    openTermsEquiv i y I (restrictResidues (J)
      (residues _ (stalkFunctionEquiv (i y) a))) =
      restrictResidues (B) (residues _ (stalkFunctionEquiv y ((E) a))) := by
  apply Branch.term_ext (L)
  intro q h
  let := q.dvr
  let : IsDiscreteValuationRing (Z.presheaf.stalk (i q.val)) := (q.map i).dvr
  rw [term_openTermsEquiv, term_restrictResidues, term_restrictResidues]
  exact (stalkResidue_pullback i q.val 1 a).symm

omit [IsNoetherian Y] [IsNoetherian Z] in
theorem open_mem_modulusMap_iff (a : K Z.functionField 2) :
    stalkFunctionEquiv y ((E) a) ∈ (modulusMap (B) 2).ker ↔
      stalkFunctionEquiv (i y) a ∈ (modulusMap (J) 2).ker := by
  rw [mem_modulusMap_iff, mem_modulusMap_iff]
  constructor
  · intro h p
    obtain ⟨q, rfl⟩ := Branch.map_surjective i p
    intro hp
    apply (open_mem_stalkCongruence_iff i q.val I 2 a).mp
    apply h q
    rw [IdealSheafData.support_comap]
    exact hp
  · intro h q hq
    rw [IdealSheafData.support_comap] at hq
    exact (open_mem_stalkCongruence_iff i q.val I 2 a).mpr (h (q.map i) hq)

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
