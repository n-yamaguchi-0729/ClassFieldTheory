/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.DisjointSupports
public import Nyll.SchemeTheory.Nisnevich.Punctures

/-! # Cohomology supported in a finite set of closed points -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    {S T R : Finset (closedPoints X)} {x : closedPoints X} {n : ℕ}

section

variable (F)

/-- Cohomology supported on a finite set of closed points. -/
def FiniteSupportH (S : Finset (closedPoints X)) (n : ℕ) : Type (u + 1) :=
  RelH F (le_top : punctured S ≤ ⊤) n

instance finiteSupportH_addCommGroup (S : Finset (closedPoints X)) (n : ℕ) :
    AddCommGroup (FiniteSupportH F S n) :=
  inferInstanceAs (AddCommGroup (RelH F (le_top : punctured S ≤ ⊤) n))

/-- Cohomology supported at a single closed point. -/
abbrev ClosedPointH (x : closedPoints X) (n : ℕ) := FiniteSupportH F {x} n

/-- Enlarge a finite support. -/
def enlargeSupport (h : S ⊆ T) (n : ℕ) :
    FiniteSupportH F S n →+ FiniteSupportH F T n :=
  relRes F le_top le_top (punctured_antitone h) le_rfl n

/-- The summand map for a closed point of the finite support. -/
abbrev pointSupport (h : x ∈ S) (n : ℕ) :
    ClosedPointH F x n →+ FiniteSupportH F S n :=
  enlargeSupport F (Finset.singleton_subset_iff.mpr h) n

/-- The map to ordinary cohomology of the scheme. -/
def forgetFinite (S : Finset (closedPoints X)) (n : ℕ) :
    FiniteSupportH F S n →+ OpenH F ⊤ n :=
  relForget F (le_top : punctured S ≤ ⊤) n

end

theorem enlargeSupport_comp (h : S ⊆ T) (k : T ⊆ R) (a : FiniteSupportH F S n) :
    enlargeSupport F k n (enlargeSupport F h n a) = enlargeSupport F (h.trans k) n a :=
  relRes_comp (F := F) le_top le_top le_top (punctured_antitone k) le_rfl
    (punctured_antitone h) le_rfl a

theorem enlargeSupport_point (h : x ∈ S) (k : S ⊆ T) (a : ClosedPointH F x n) :
    enlargeSupport F k n (pointSupport F h n a) = pointSupport F (k h) n a :=
  enlargeSupport_comp _ _ a

theorem forgetFinite_enlarge (h : S ⊆ T) (a : FiniteSupportH F S n) :
    forgetFinite F T n (enlargeSupport F h n a) = forgetFinite F S n a :=
  (relForget_res (F := F) le_top le_top (punctured_antitone h) le_rfl a).trans (openRes_id _)

theorem relH_empty {A U : X.Opens} (h : A ≤ U) (he : A = U) (a : RelH F h n) : a = 0 := by
  subst A
  let J := X.smallNisnevichTopology
  let f := testMap h
  have hf : (free J).map f = 𝟙 _ := by
    rw [show f = 𝟙 _ from testMap_id _, (free J).map_id]
  have hid : 𝟙 (pair J f) = 0 := by
    apply (cancel_epi (quotient J f)).mp
    rw [Category.comp_id, comp_zero]
    have hz : (free J).map f ≫ quotient J f = 0 := cokernel.condition _
    rw [hf, Category.id_comp] at hz
    exact hz
  exact (pull_id a).symm.trans ((congrArg (fun l : pair J f ⟶ pair J f => pull l F n a)
    hid).trans (pull_zero a))

theorem finiteSupportH_empty (a : FiniteSupportH F ∅ n) : a = 0 :=
  relH_empty (F := F) (le_top : punctured (∅ : Finset (closedPoints X)) ≤ ⊤)
    punctured_empty a

section

variable [DecidableEq (closedPoints X)]

/-- Splitting off one point of a finite support. -/
def insertSupportEquiv (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (h : x ∉ S) (n : ℕ) :
    ClosedPointH F x n × FiniteSupportH F S n ≃+ FiniteSupportH F (insert x S) n :=
  AddEquiv.ofBijective ((pointSupport F (Finset.mem_insert_self x S) n).coprod
    (enlargeSupport F (Finset.subset_insert x S) n))
    (relRes_disjoint_bijective le_top le_top (punctured_antitone
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self x S)))
      (punctured_antitone (Finset.subset_insert x S)) (punctured_insert x S).ge
      (punctured_sup h) F n)

theorem insertSupportEquiv_apply (h : x ∉ S) (a : ClosedPointH F x n)
    (b : FiniteSupportH F S n) :
    insertSupportEquiv F h n (a, b) = pointSupport F (Finset.mem_insert_self x S) n a +
      enlargeSupport F (Finset.subset_insert x S) n b := rfl

end

end AlgebraicGeometry.Scheme.Nisnevich
