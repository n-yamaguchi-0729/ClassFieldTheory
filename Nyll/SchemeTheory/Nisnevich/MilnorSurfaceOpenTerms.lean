/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceOpenPush

/-! # The equivalence of branch terms over an open immersion

Transport over an equality of ideals is kept separate to allow direct
application to a factorization of the structural map. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Order Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

open RingMilnor RingMilnor.Surface

variable {X Y Z : Scheme.{u}} (i : Y ⟶ Z) [IsOpenImmersion i] (y : Y)
    (I : Z.IdealSheafData)

local notation "L" => I.comap i
local notation "B" => IdealSheafData.stalkIdeal (I.comap i) y
local notation "J₀" => I.stalkIdeal (i y)

theorem openTermsPush_bijective :
    Function.Bijective (openTermsPush i I (y := y)) := by
  constructor
  · intro a b h
    apply Branch.term_ext (L)
    intro q hq
    apply (openUnitEquiv i q).symm.injective
    rw [← term_openTermsPush i I q hq, ← term_openTermsPush i I q hq, h]
  · apply Branch.surjective_of_putTerm I
    intro p hp a
    obtain ⟨q, rfl⟩ := Branch.map_surjective i p
    have hq := Branch.over_notMem i I (q.map i) hp q rfl
    refine ⟨Branch.putTerm (L) q hq (openUnitEquiv i q a), ?_⟩
    rw [openTermsPush_putTerm, AddEquiv.symm_apply_apply]

/-- Identifying the interior branch functions on the open with the ambient ones. -/
def openTermsEquiv : BranchTerms (J₀) ≃+ BranchTerms (B) :=
  (AddEquiv.ofBijective _ (openTermsPush_bijective i y I)).symm

theorem openTermsEquiv_symm (a : BranchTerms (B)) :
    (openTermsEquiv i y I).symm a = openTermsPush i I a := rfl

theorem term_openTermsEquiv (q : Branch y) (h : q.val ∉ (L).support) (b : BranchTerms (J₀)) :
    Branch.term (L) (openTermsEquiv i y I b) q h =
      Branch.pullUnit i q rfl (Branch.term I b (q.map i) (Branch.map_notMem i I q h)) := by
  apply (openUnitEquiv i q).symm.injective
  rw [← term_openTermsPush, ← openTermsEquiv_symm, AddEquiv.symm_apply_apply,
    ← openUnitEquiv_apply, AddEquiv.symm_apply_apply]

theorem openTermsEquiv_symm_putTerm (q : Branch y) (h : q.val ∉ (L).support)
    (a : K (Z.residueField (q.map i).val) 1) :
    (openTermsEquiv i y I).symm (Branch.putTerm (L) q h (Branch.pullUnit i q rfl a)) =
      Branch.putTerm I (q.map i) (Branch.map_notMem i I q h) a := by
  rw [openTermsEquiv_symm, openTermsPush_putTerm, ← openUnitEquiv_apply, AddEquiv.symm_apply_apply]

/-- Transport of branch terms along an equality of the modulus ideals. -/
def changeTerms {I J : Y.IdealSheafData} (e : I = J) :
    BranchTerms (I.stalkIdeal y) ≃+ BranchTerms (J.stalkIdeal y) := by
  subst J
  exact AddEquiv.refl _

theorem changeTerms_symm_putTerm {I J : Y.IdealSheafData} (e : I = J) (q : Branch y)
    (h : q.val ∉ J.support) (a : K (Y.residueField q.val) 1) :
    (changeTerms y e).symm (Branch.putTerm J q h a) =
      Branch.putTerm I q (e.symm ▸ h) a := by
  subst J
  rfl

section Over

variable (g : Z ⟶ X) (f : Y ⟶ X) (e : i ≫ g = f)

omit [IsOpenImmersion i] in
theorem comap_over (e : i ≫ g = f) (D : X.IdealSheafData) :
    (D.comap g).comap i = D.comap f := by
  rw [← IdealSheafData.comap_comp, e]

/-- The equivalence for a chart factored through an open of another scheme. -/
def openTermsOver (e : i ≫ g = f) (y : Y) (D : X.IdealSheafData) :
    BranchTerms ((D.comap g).stalkIdeal (i y)) ≃+ BranchTerms ((D.comap f).stalkIdeal y) :=
  (openTermsEquiv i y (D.comap g)).trans (changeTerms y (comap_over i g f e D))

theorem openTermsOver_symm_putTerm (y : Y) (D : X.IdealSheafData) (q : Branch y)
    (h : q.val ∉ (D.comap f).support) (h' : (q.map i).val ∉ (D.comap g).support)
    (a : K (Z.residueField (q.map i).val) 1) :
    (openTermsOver i g f e y D).symm (Branch.putTerm (D.comap f) q h (Branch.pullUnit i q rfl a)) =
      Branch.putTerm (D.comap g) (q.map i) h' a := by
  rw [openTermsOver, AddEquiv.symm_trans_apply, changeTerms_symm_putTerm,
    openTermsEquiv_symm_putTerm]

theorem openTermsOver_symm_pullUnit [Etale f] {y : Y} (D : X.IdealSheafData)
    {p : Branch (f y)} (h : p.val ∉ D.support) (q : Branch y) (hq : q.map f = p)
    (h' : (q.map i).val ∉ (D.comap g).support) (a : K (X.residueField p.val) 1) :
    (openTermsOver i g f e y D).symm
      (Branch.putTerm (D.comap f) q (Branch.over_notMem f D p h q hq)
        (Branch.pullUnit f q hq a)) =
      Branch.putTerm (D.comap g) (q.map i) h'
        (Branch.pullResidue g (q.map i) (Branch.over_open i g f e hq) a) := by
  rw [Branch.pullUnit_open i g f e q hq]
  exact openTermsOver_symm_putTerm i g f e y D q _ h' _

end Over

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
