/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureSum
public import Nyll.SchemeTheory.Nisnevich.DisjointSupports

/-! # Finite support in the punctured germ

Two distinct branches through a point of codimension two are
disjoint on a sufficiently small punctured neighbourhood.
Splitting off one branch at a time gives the direct-sum description. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

variable [IsIntegral X] {P Q T : Pair x}

open scoped DirectSum

variable (hd : coheight x = 2)

theorem empty_pairH (h : x ∈ U) (a : PairH F (Pair.finite hd h ∅) n) : a = 0 := by
  have e : (Pair.finite hd h ∅).lower = U ⊓ awayPoint x := by
    change (U ⊓ awayPoint x) ⊓ away (∅ : Finset (Branch x)) = _
    rw [away_empty, inf_top_eq]
  exact relH_empty (F := F) (n := n) (Pair.finite hd h ∅).le e a

open Classical in
theorem finite_pair_split (h : x ∈ U) (p : Branch x) (S : Finset (Branch x))
    (he : U ⊓ awayPoint x ≤ away S ⊔ awayPoint p.val)
    (a : PairH F (Pair.finite hd h (insert p S)) n) :
    ∃ (b : ClosureH F p.val (U ⊓ awayPoint x) n) (c : PairH F (Pair.finite hd h S) n),
      pairClass F (Pair.finite hd h (insert p S)) n a =
        singleClass hd p h F n b + pairClass F (Pair.finite hd h S) n c := by
  let L := Pair.single hd h p
  let M := Pair.finite hd h S
  let T := Pair.finite hd h (insert p S)
  have eq : T.lower = L.lower ⊓ M.lower := by
    change (U ⊓ awayPoint x) ⊓ away (insert p S) =
      ((U ⊓ awayPoint x) ⊓ awayPoint p.val) ⊓ ((U ⊓ awayPoint x) ⊓ away S)
    rw [away_insert]
    exact le_antisymm (fun _ hz => ⟨⟨hz.1, hz.2.1⟩, hz.1, hz.2.2⟩)
      (fun _ hz => ⟨hz.1.1, hz.1.2, hz.2.2⟩)
  have i : L ≤ T := ⟨le_rfl, eq.le.trans inf_le_left⟩
  have j : M ≤ T := ⟨le_rfl, eq.le.trans inf_le_right⟩
  have w : U ⊓ awayPoint x ≤ L.lower ⊔ M.lower := by
    intro z hz
    exact (he hz).elim (fun hs => Or.inr ⟨hz, hs⟩) (fun hp => Or.inl ⟨hz, hp⟩)
  obtain ⟨⟨b, c⟩, hb⟩ := (relRes_disjoint_bijective L.le M.le i.2 j.2 eq.ge w F n).surjective a
  have hs : pairRes F i n b + pairRes F j n c = a := hb
  exact ⟨b, c, (congrArg (pairClass F T n) hs.symm).trans
    ((map_add _ _ _).trans (congrArg₂ (· + ·) (pairClass_res i b) (pairClass_res j c)))⟩

variable [NoetherianSpace X]

theorem finite_pair_mem_range (h : x ∈ U) (S : Finset (Branch x))
    (a : PairH F (Pair.finite hd h S) n) :
    pairClass F (Pair.finite hd h S) n a ∈ (branchSum hd F n).range := by
  classical
  induction S using Finset.induction_on generalizing U with
  | empty =>
    rw [empty_pairH hd h a, map_zero]
    exact AddSubgroup.zero_mem _
  | @insert p S hp ih =>
    obtain ⟨V, k, e⟩ := p.exists_near hd (away S) ((branch_mem_away p S).mpr hp)
    have hw : x ∈ U ⊓ V := ⟨h, k⟩
    have he : (U ⊓ V) ⊓ awayPoint x ≤ away S ⊔ awayPoint p.val :=
      (inf_le_inf_right _ inf_le_right).trans e
    have i : Pair.finite hd h (insert p S) ≤ Pair.finite hd hw (insert p S) :=
      ⟨inf_le_left, inf_le_inf_right _ (inf_le_inf_right _ inf_le_left)⟩
    obtain ⟨b, c, hs⟩ := finite_pair_split hd hw p S he (pairRes F i n a)
    rw [← pairClass_res i, hs]
    exact AddSubgroup.add_mem _ (singleClass_mem_range hd p hw b) (ih hw c)

theorem branchSum_surjective (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (n : ℕ) : Function.Surjective (branchSum hd F n) := by
  intro c
  obtain ⟨P, a, rfl⟩ := exists_pairClass hd c
  obtain ⟨S, U, h, i⟩ := P.exists_finite hd
  rw [← pairClass_res i]
  exact finite_pair_mem_range hd h S (pairRes F i n a)

/-- All degrees of cohomology with support in the branches of the punctured germ. -/
def branchEquiv (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    (⨁ p : Branch x, PointH F p.val n) ≃+ PairGerm F x n :=
  AddEquiv.ofBijective (branchSum hd F n)
    ⟨branchSum_injective hd F n, branchSum_surjective hd F n⟩

theorem branchEquiv_symm_apply (a : PairGerm F x n) (p : Branch x) :
    (branchEquiv hd F n).symm a p = component p hd F n a := by
  obtain ⟨b, rfl⟩ := (branchEquiv hd F n).surjective a
  rw [AddEquiv.symm_apply_apply]
  exact (component_branchSum hd p b).symm

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
