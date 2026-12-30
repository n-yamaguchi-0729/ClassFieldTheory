/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PointCohomology

/-! # Finite punctures compute cohomology at one-dimensional points

Although the punctured opens need not be cofinal among neighbourhoods,
excision supplies representatives on such opens and detects equality
after removing more closed points. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    {S T R : Finset (closedPoints X)} {x : closedPoints X} {n : ℕ} {p : PointOne X}

/-- The local class of a representative away from finitely many closed points. -/
abbrev puncturedClass (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (p : PointOne X) (S : Finset (closedPoints X)) (n : ℕ) :
    ClosureH F p.val (punctured S) n →+ PointH F p.val n :=
  pointClass F p.val (p.mem_punctured S) n

theorem puncturedClass_res (h : S ⊆ T) (a : ClosureH F p.val (punctured S) n) :
    puncturedClass F p T n (closureRes F p.val (punctured_antitone h) n a) =
      puncturedClass F p S n a :=
  pointClass_res _ _ a

variable [NoetherianSpace X]

theorem exists_puncturedClass (p : PointOne X) (c : PointH F p.val n) :
    ∃ (S : Finset (closedPoints X)) (a : ClosureH F p.val (punctured S) n),
      puncturedClass F p S n a = c := by
  obtain ⟨U, hu, b, rfl⟩ := exists_pointClass c
  obtain ⟨S, hs⟩ := p.exists_punctured_subset hu
  have h : punctured S ≤ (U ⊓ punctured S) ⊔ awayPoint p.val :=
    fun _ hz => (hs hz).imp_left (fun hu => ⟨hu, hz⟩)
  obtain ⟨a, ha⟩ := (closureRes_bijective p.val inf_le_right h F n).surjective
    (closureRes F p.val inf_le_left n b)
  have hp : p.val ∈ U ⊓ punctured S := ⟨hu, p.mem_punctured S⟩
  exact ⟨S, a, (pointClass_res hp inf_le_right a).symm.trans
    ((congrArg (pointClass F p.val hp n) ha).trans (pointClass_res hp inf_le_left b))⟩

theorem puncturedClass_eq_zero_iff (p : PointOne X) (a : ClosureH F p.val (punctured S) n) :
    puncturedClass F p S n a = 0 ↔ ∃ (T : Finset (closedPoints X)) (h : S ⊆ T),
      closureRes F p.val (punctured_antitone h) n a = 0 := by
  classical
  constructor
  · intro ha
    obtain ⟨U, hu, i, hi⟩ := (pointClass_eq_zero_iff (p.mem_punctured S) a).mp ha
    obtain ⟨R, hr⟩ := p.exists_punctured_subset hu
    let T := S ∪ R
    have h : punctured T ≤ (U ⊓ punctured T) ⊔ awayPoint p.val := by
      intro z hz
      exact (hr (punctured_antitone (show R ⊆ T from Finset.subset_union_right) hz)).imp_left
        (fun hu => ⟨hu, hz⟩)
    refine ⟨T, Finset.subset_union_left, ?_⟩
    apply (closureRes_bijective p.val inf_le_right h F n).injective
    rw [closureRes_comp, ← closureRes_comp inf_le_left i a, hi, map_zero, map_zero]
  · rintro ⟨T, h, he⟩
    rw [← puncturedClass_res (p := p) h a, he, map_zero]

end AlgebraicGeometry.Scheme.Nisnevich
