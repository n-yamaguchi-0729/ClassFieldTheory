/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceOpenRelations
public import Nyll.SchemeTheory.Nisnevich.PunctureChartFiber

/-! # The ambient fibre criterion for extending branch characters

For a pointed étale chart that factors as an open followed by a map
to the base, the extension criterion can be checked directly at the
ambient point. No étaleness away from the chart is needed. -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

open RingMilnor RingMilnor.Surface MilnorSupport

variable {X Y Z : Scheme.{u}} (i : Y ⟶ Z) [IsOpenImmersion i] (g : Z ⟶ X)
    (f : Y ⟶ X) [Etale f] (e : i ≫ g = f) (y : Y) (D : X.IdealSheafData)
    {C : Type v} [AddCommGroup C]

theorem Branch.notMem_over {x : X} (h : x ∉ D.support) {z : Z} (q : Branch z)
    (e : g q.val = x) : q.val ∉ (D.comap g).support := by
  rw [IdealSheafData.support_comap]
  exact show g q.val ∉ D.support from e.symm ▸ h

theorem sum_restrictBranchCharacter [IsNoetherian Y]
    (ψ : BranchTerms ((D.comap g).stalkIdeal (i y)) →+ C)
    (p : Branch (f y)) (h : p.val ∉ D.support) (a : K (X.residueField p.val) 1) :
    letI : Fintype {q : Branch y // q.map f = p} := (Branch.finite_map f p).fintype
    (∑ q : {q : Branch y // q.map f = p},
      restrictBranchCharacter i g f e y D ψ
        (Branch.putTerm (D.comap f) q.val (Branch.over_notMem f D p h q.val q.property)
          (Branch.pullUnit f q.val q.property a))) =
      ∑ᶠ q : {q : Branch (i y) // g q.val = p.val},
        ψ (Branch.putTerm (D.comap g) q.val (Branch.notMem_over g D h q.val q.property)
          (Branch.pullResidue g q.val q.property a)) := by
  let := (Branch.finite_map f p).fintype
  rw [← finsum_comp_equiv (Branch.openFiberEquiv i g f e p), finsum_eq_sum_of_fintype]
  apply Finset.sum_congr rfl
  intro q _
  exact congrArg ψ (openTermsOver_symm_pullUnit i g f e D h q.val q.property
    (Branch.notMem_over g D h _ (Branch.over_open i g f e q.property)) a)

section Chart

attribute [local instance] smallNisnevichGrothendieck

variable {P : X.Etale} [IsIntegral X] [IsNoetherian X] [IsNormal X]
    [IsIntegral P.left] [IsNoetherian P.left] [IsNormal P.left]
    (j : P.left ⟶ Z) [IsOpenImmersion j] (e : j ≫ g = schemeMap P) {z : P.left}
    (hi : genericPoint X ∉ D.support)
    (c : PointExcision (schemeMap P) (schemeMap P z) z)
    (hd : coheight (schemeMap P z) = 2) (he : coheight z = 2)

include hi in
theorem comp_chartBranchPull_iff_open_finsum
    (φ : BranchTerms (D.stalkIdeal (schemeMap P z)) →+ C)
    (ψ : BranchTerms ((D.comap g).stalkIdeal (j z)) →+ C) :
    (restrictBranchCharacter j g (schemeMap P) e z D ψ).comp (chartBranchPull D c hd he) = φ ↔
      ∀ (p : Branch (schemeMap P z)) (h : p.val ∉ D.support) (a : K (X.residueField p.val) 1),
        (∑ᶠ q : {q : Branch (j z) // g q.val = p.val},
          ψ (Branch.putTerm (D.comap g) q.val (Branch.notMem_over g D h q.val q.property)
            (Branch.pullResidue g q.val q.property a))) = φ (Branch.putTerm D p h a) := by
  rw [comp_chartBranchPull_iff_sum D hi c hd he]
  exact forall_congr' fun p => forall_congr' fun h => forall_congr' fun a =>
    (congrArg (· = φ (Branch.putTerm D p h a))
      (sum_restrictBranchCharacter j g (schemeMap P) e z D ψ p h a)).to_iff

end Chart

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
