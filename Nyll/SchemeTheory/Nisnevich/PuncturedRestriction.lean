/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.VanishingOpen
public import Mathlib.Topology.KrullDimension
import StacksFrontier.AlgebraicGeometry.Chow.RationalFunctions.Etale

/-! # Killing classes on punctured neighbourhoods

A class supported in codimension at least `n` on an open cannot meet a
strict generalization of an omitted point of codimension less than
`n + 1`. Near the omitted point its restriction therefore vanishes. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V W : X.Etale}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

/-- Restrict a class to an open punctured neighbourhood where it vanishes,
retaining a prescribed upper bound on the neighbourhood. -/
theorem exists_punctured_restriction_zero [NoetherianSpace V.left]
    (f : V ⟶ U) [IsOpenImmersion f.left] (y : U.left) (hy : y ∉ Set.range f.left)
    (hc : coheight y < (n : ℕ∞) + 1) (D : U.left.Opens) (hd : y ∈ D)
    (b : cohomology V F n) (A : V.left.Opens) (ha : res F (openInclusion V A) n b = 0)
    (hz : ∀ z : V.left, z ∉ A → n ≤ coheight z) :
    ∃ D' : U.left.Opens, y ∈ D' ∧ D' ≤ D ∧
      res F (pullback.fst f (openInclusion U D')) n b = 0 := by
  have hn (z : V.left) (h : z ∉ A) (hzy : f.left z ⤳ y) : False := by
    have hlt : y < f.left z :=
      ⟨hzy, fun h' => hy ⟨z, (hzy.antisymm h').eq⟩⟩
    apply hc.not_ge
    have h' : n ≤ coheight (f.left z) :=
      (hz z h).trans (coheight_eq_of_etale f.left z).symm.le
    exact (add_le_add_left h' 1).trans (coheight_add_one_le hlt)
  obtain ⟨E, he, hE⟩ := exists_open_avoiding_image f.left A.isOpen.isClosed_compl y hn
  let D' := D ⊓ E
  let j := openInclusion U D'
  refine ⟨D', ⟨hd, he⟩, inf_le_left, res_zero_of_range_subset (openInclusion V A)
    (pullback.fst f j) ?_ b ha⟩
  rw [range_openInclusion]
  rintro _ ⟨t, rfl⟩
  by_contra ht
  apply hE _ ht
  have he' : f.left ((pullback.fst f j).left t) = j.left ((pullback.snd f j).left t) :=
    congrArg (fun l : pullback f j ⟶ U => l.left t) pullback.condition
  have hmem : j.left ((pullback.snd f j).left t) ∈ D' := by
    rw [← SetLike.mem_coe, ← range_openInclusion U D']
    exact ⟨_, rfl⟩
  exact (congrArg (fun z => z ∈ E) he').mpr hmem.2

theorem resSupport_connecting_zero (f : V ⟶ U) [Mono f] (j : W ⟶ U)
    (a : cohomology V F n) (ha : res F (pullback.fst f j) n a = 0) :
    resSupport F f j (n + 1) (connecting F f n a) = 0 := by
  rw [resSupport, ← connecting_map _ _ _ _ _ a, ha, map_zero]

end AlgebraicGeometry.Scheme.Nisnevich
