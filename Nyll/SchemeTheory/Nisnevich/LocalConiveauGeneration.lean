/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauSum
public import Nyll.SchemeTheory.Nisnevich.DisjointSupports

/-! # Local cohomology on a stratum is the sum over its points

After shrinking, the support lies in the union of finitely many
point closures. Excision separates these closures because their
intersections avoid the stratum under consideration.
-/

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

theorem empty_pairH (h : Below x (r + 1) U) (a : PairH F (Pair.finite h ∅) n) : a = 0 := by
  have e : (Pair.finite h ∅).lower = U := by
    change U ⊓ outside (∅ : Finset (Stratum x r)) = _
    rw [outside_empty, inf_top_eq]
  exact relH_empty (F := F) (n := n) (Pair.finite h ∅).le e a

open Classical in
theorem finite_pair_split (h : Below x (r + 1) U) (p : Stratum x r) (S : Finset (Stratum x r))
    (he : U ≤ outside S ⊔ awayPoint p.val)
    (a : PairH F (Pair.finite h (insert p S)) n) :
    ∃ (b : ClosureH F p.val U n) (c : PairH F (Pair.finite h S) n),
      layerClass F (Pair.finite h (insert p S)) n a =
        singleClass p h F n b + layerClass F (Pair.finite h S) n c := by
  let L := Pair.single h p
  let M := Pair.finite h S
  let T := Pair.finite h (insert p S)
  have eq : T.lower = L.lower ⊓ M.lower := by
    change U ⊓ outside (insert p S) =
      (U ⊓ awayPoint p.val) ⊓ (U ⊓ outside S)
    rw [outside_insert]
    exact le_antisymm (fun _ hz => ⟨⟨hz.1, hz.2.1⟩, hz.1, hz.2.2⟩)
      (fun _ hz => ⟨hz.1.1, hz.1.2, hz.2.2⟩)
  have i : L ≤ T := ⟨le_rfl, eq.le.trans inf_le_left⟩
  have j : M ≤ T := ⟨le_rfl, eq.le.trans inf_le_right⟩
  have w : U ≤ L.lower ⊔ M.lower := by
    intro z hz
    exact (he hz).elim (fun hs => Or.inr ⟨hz, hs⟩) (fun hp => Or.inl ⟨hz, hp⟩)
  obtain ⟨⟨b, c⟩, hb⟩ := (relRes_disjoint_bijective L.le M.le i.2 j.2 eq.ge w F n).surjective a
  have hs : pairRes F i n b + pairRes F j n c = a := hb
  exact ⟨b, c, (congrArg (layerClass F T n) hs.symm).trans
    ((map_add _ _ _).trans (congrArg₂ (· + ·) (layerClass_res i b) (layerClass_res j c)))⟩

theorem finite_pair_mem_range (h : Below x (r + 1) U) (S : Finset (Stratum x r))
    (a : PairH F (Pair.finite h S) n) :
    layerClass F (Pair.finite h S) n a ∈ (sumPoints F x r n).range := by
  classical
  induction S using Finset.induction_on generalizing U with
  | empty =>
    rw [empty_pairH h a, map_zero]
    exact AddSubgroup.zero_mem _
  | @insert p S hp ih =>
    have hw := h.inf (separated p S hp)
    have he : U ⊓ (outside S ⊔ awayPoint p.val) ≤ outside S ⊔ awayPoint p.val := inf_le_right
    have i : Pair.finite h (insert p S) ≤ Pair.finite hw (insert p S) :=
      ⟨inf_le_left, inf_le_inf_right _ inf_le_left⟩
    obtain ⟨b, c, hs⟩ := finite_pair_split hw p S he (pairRes F i n a)
    rw [← layerClass_res i, hs]
    exact AddSubgroup.add_mem _ (singleClass_mem_range p hw b) (ih hw c)

variable [NoetherianSpace X]

theorem sumPoints_surjective (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (n : ℕ) : Function.Surjective (sumPoints F x r n) := by
  intro c
  obtain ⟨P, a, rfl⟩ := exists_layerClass c
  obtain ⟨S, U, h, i⟩ := P.exists_finite
  rw [← layerClass_res i]
  exact finite_pair_mem_range h S (pairRes F i n a)

/-- All degrees of local cohomology with support on a codimension stratum. -/
def layerEquiv (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (x : X)
    (r n : ℕ) :
    (⨁ p : Stratum x r, PointH F p.val n) ≃+ Layer F x r n :=
  AddEquiv.ofBijective (sumPoints F x r n)
    ⟨sumPoints_injective F n, sumPoints_surjective F n⟩

theorem layerEquiv_symm_apply (a : Layer F x r n) (p : Stratum x r) :
    (layerEquiv F x r n).symm a p = component p F n a := by
  obtain ⟨b, rfl⟩ := (layerEquiv F x r n).surjective a
  rw [AddEquiv.symm_apply_apply]
  exact (component_sumPoints p b).symm

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
