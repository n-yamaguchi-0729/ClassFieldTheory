/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauTerms

/-! # Cokernel description of the highest cohomology of a punctured germ

The two terms are indexed by generizations of codimension two and one
less than the central point. The construction needs no dimension bound
on the ambient scheme. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {P Q T : Pair x r}

open DirectSum

open Puncture (Germ)

variable [IsNoetherian X]

theorem termsToGerm_surjective (hd : coheight x = ((r + 1 : ℕ) : ℕ∞))
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (hn : r ≤ n) :
    Function.Surjective (termsToGerm hd F n) :=
  (toGerm_surjective hd F hn).comp (layerEquiv F x r n).surjective

variable (hd : coheight x = ((r + 2 : ℕ) : ℕ∞)) (hn : r ≤ n)

include hn in
theorem termsToGerm_eq_zero_iff (a : Terms F x (r + 1) (n + 1)) :
    termsToGerm hd F (n + 1) a = 0 ↔ ∃ b, termBoundary F x r n b = a := by
  constructor
  · rw [termsToGerm_apply, toGerm_eq_zero_iff hd hn]
    rintro ⟨b, he⟩
    refine ⟨(layerEquiv F x r n).symm b, (layerEquiv F x (r + 1) (n + 1)).injective ?_⟩
    rw [layerEquiv_termBoundary, AddEquiv.apply_symm_apply, he]
  · rintro ⟨b, rfl⟩
    exact termsToGerm_termBoundary hd b

include hn in
theorem range_termBoundary (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) :
    (termBoundary F x r n).range = (termsToGerm hd F (n + 1)).ker :=
  AddSubgroup.ext fun _ => (termsToGerm_eq_zero_iff hd hn _).symm

/-- Local coniveau presentation of punctured cohomology at a point of codimension
`r + 2`. The diagonal case is `n = r`. -/
def cokernelEquiv (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) :
    (Terms F x (r + 1) (n + 1) ⧸ (termBoundary F x r n).range) ≃+ Germ F x (n + 1) :=
  (QuotientAddGroup.congr _ _ (AddEquiv.refl _)
    (by
      change (termBoundary F x r n).range.map (AddMonoidHom.id _) = _
      rw [AddSubgroup.map_id, range_termBoundary hd hn])).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (termsToGerm hd F (n + 1))
      (termsToGerm_surjective hd F (Nat.succ_le_succ hn)))

theorem cokernelEquiv_mk (a : Terms F x (r + 1) (n + 1)) :
    cokernelEquiv hd hn F (QuotientAddGroup.mk a) = termsToGerm hd F (n + 1) a := rfl

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
