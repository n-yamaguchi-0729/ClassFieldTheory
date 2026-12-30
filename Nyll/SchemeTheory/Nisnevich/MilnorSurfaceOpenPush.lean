/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceOpenFiber

/-! # Branch terms under an open immersion

Writing every summand in geometric residue field coordinates, carry it
to the unique corresponding ambient branch by the inverse of the
residue field isomorphism. -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace Order Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

open RingMilnor RingMilnor.Surface

namespace Branch

variable {X : Scheme.{u}} {x : X} (I : X.IdealSheafData)
    {C : Type v} [AddCommGroup C]
    (φ : ∀ p : Branch x, p.val ∉ I.support → (K (X.residueField p.val) 1 →+ C))

local notation "J" => I.stalkIdeal x

open scoped Classical in
/-- Assemble a homomorphism from the geometric branch functions. -/
def desc : BranchTerms (J) →+ C :=
  DirectSum.toAddMonoid fun t : InteriorPrime (J) =>
    (φ (heightOnePrimeEquivCoheightOneGenerization x t.val)
      ((Puncture.mem_support_iff I x t.val).not.mpr t.property)).comp
      (stalkBranchEquiv x t.val).symm.toAddMonoidHom

theorem desc_putBranch (p : Branch x) (hp : p.val ∉ I.support) (t : InteriorPrime (J))
    (e : heightOnePrimeEquivCoheightOneGenerization x t.val = p)
    (a : K (X.residueField p.val) 1) :
    desc I φ (putBranch (J) t (p.unitOfPrime t.val e a)) = φ p hp a := by
  classical
  subst p
  rw [putBranch_eq_of, desc, DirectSum.toAddMonoid_of]
  exact congrArg (φ _ hp) ((stalkBranchEquiv x t.val).symm_apply_apply a)

theorem desc_putTerm (p : Branch x) (hp : p.val ∉ I.support) (a : K (X.residueField p.val) 1) :
    desc I φ (putTerm I p hp a) = φ p hp a :=
  desc_putBranch I φ p hp ⟨p.prime, (p.mem_support_iff I).not.mp hp⟩ p.point_prime a

theorem surjective_of_putTerm (ψ : C →+ BranchTerms (J))
    (h : ∀ (p : Branch x) (hp : p.val ∉ I.support) a, putTerm I p hp a ∈ ψ.range) :
    Function.Surjective ψ := by
  have e : QuotientAddGroup.mk' ψ.range = 0 :=
    hom_ext I fun p hp a => (QuotientAddGroup.eq_zero_iff _).mpr (h p hp a)
  intro b
  exact (QuotientAddGroup.eq_zero_iff b).mp (DFunLike.congr_fun e b)

end Branch

variable {Y Z : Scheme.{u}} (i : Y ⟶ Z) [IsOpenImmersion i] {y : Y}
    (I : Z.IdealSheafData)

local notation "L" => I.comap i
local notation "B" => IdealSheafData.stalkIdeal (I.comap i) y
local notation "J" => I.stalkIdeal (i y)

/-- The branch field over an open immersion, in geometric coordinates. -/
def openUnitEquiv (q : Branch y) :
    K (Z.residueField (q.map i).val) 1 ≃+ K (Y.residueField q.val) 1 :=
  symbolsEquiv (asIso (i.residueFieldMap q.val)).commRingCatIsoToRingEquiv 1

theorem openUnitEquiv_apply (q : Branch y) (a : K (Z.residueField (q.map i).val) 1) :
    openUnitEquiv i q a = Branch.pullUnit i q rfl a := rfl

/-- Extension of an interior family to the same branches in the ambient scheme. -/
def openTermsPush : BranchTerms (B) →+ BranchTerms (J) :=
  Branch.desc (L) fun q h =>
    (Branch.putTerm I (q.map i) (Branch.map_notMem i I q h)).comp
      (openUnitEquiv i q).symm.toAddMonoidHom

theorem openTermsPush_putTerm (q : Branch y) (h : q.val ∉ (L).support)
    (a : K (Y.residueField q.val) 1) :
    openTermsPush i I (Branch.putTerm (L) q h a) =
      Branch.putTerm I (q.map i) (Branch.map_notMem i I q h) ((openUnitEquiv i q).symm a) := by
  rw [openTermsPush, Branch.desc_putTerm]
  rfl

theorem term_openTermsPush (q : Branch y) (h : q.val ∉ (L).support) (b : BranchTerms (B)) :
    Branch.term I (openTermsPush i I b) (q.map i) (Branch.map_notMem i I q h) =
      (openUnitEquiv i q).symm (Branch.term (L) b q h) := by
  have e : (Branch.termHom I (q.map i) (Branch.map_notMem i I q h)).comp
      (openTermsPush i I) =
      (openUnitEquiv i q).symm.toAddMonoidHom.comp (Branch.termHom (L) q h) := by
    apply Branch.hom_ext (L)
    intro p hp a
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, Branch.termHom_apply,
      Branch.termHom_apply, openTermsPush_putTerm]
    by_cases ep : p = q
    · subst p
      rw [Branch.term_putTerm, Branch.term_putTerm]
      rfl
    · rw [Branch.term_putTerm_ne _ _ _ _ _ ((Branch.map_injective i).ne ep),
        Branch.term_putTerm_ne _ _ _ _ _ ep, map_zero]
  exact DFunLike.congr_fun e b

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
