/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PuncturedRestriction
public import Nyll.SchemeTheory.Nisnevich.ExcisionChart
import StacksFrontier.AlgebraicGeometry.Chow.RationalFunctions.Etale

/-! # The dimension bound for Nisnevich cohomology with supports

We show that a degree-`n` class can be supported in codimension at
least `n`. For the induction step a supported lift at a generic point
becomes a boundary on an affine étale neighbourhood. The lower-degree
bound kills the class on a punctured neighbourhood, and excision
transfers the vanishing back to a Zariski open. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V W : X.Etale}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} [IsLocallyNoetherian X] {n : ℕ}

private theorem vanishesAt_generic_step
    (ih : ∀ {T : X.Etale} [NoetherianSpace T.left] (b : cohomology T F n),
      ∃ D : T.left.Opens, res F (openInclusion T D) n b = 0 ∧
        ∀ z : T.left, z ∉ D → n ≤ coheight z)
    (f : V ⟶ U) [IsOpenImmersion f.left] (x : U.left) (hx : x ∉ Set.range f.left)
    (hc : coheight x < (n : ℕ∞) + 1) (h : (Set.range f.left)ᶜ ⊆ closure {x})
    (a : supported f F (n + 1)) : VanishesAt f x a := by
  obtain ⟨W, hw, j, y, D, hy, hd, hz, he⟩ :=
    cohomology_excision_chart x n (forgetSupport F f (n + 1) a)
  let g := pullback.snd f j
  have hg : IsOpenImmersion g.left := open_pullback_snd f j
  have : Mono g := mono_of_open g
  have : Etale (show W.left ⟶ X from W.hom) := W.prop
  have : IsLocallyNoetherian W.left :=
    LocallyOfFiniteType.isLocallyNoetherian (Y := X) W.hom
  have : IsNoetherian W.left := {}
  have : NoetherianSpace (pullback f j).left := g.left.isOpenEmbedding.isInducing.noetherianSpace
  have hgy : y ∉ Set.range g.left := by
    rw [show g = pullback.snd f j from rfl, mem_range_pullback_snd, hy]
    exact hx
  have hcy : coheight y < (n : ℕ∞) + 1 := by
    have e : coheight (j.left y) = coheight y := coheight_eq_of_etale j.left y
    rw [← e, hy]
    exact hc
  obtain ⟨b, hb⟩ := (forgetSupport_eq_zero_iff g (resSupport F f j (n + 1) a)).mp
    ((forgetSupport_map g f (pullback.fst f j) j pullback.condition a).trans hz)
  obtain ⟨A, ha, hA⟩ := ih b
  obtain ⟨D', hd', hl, hr⟩ :=
    exists_punctured_restriction_zero g y hgy hcy D hd b A ha hA
  obtain ⟨B, hB, ht⟩ := he D' hd' hl
  have hb' : resSupport F f (openInclusion W D' ≫ j) (n + 1) a = 0 := by
    apply resSupport_zero_comp
    rw [← hb]
    exact resSupport_connecting_zero g _ b hr
  refine ⟨_, openInclusion U B, inferInstance, ?_,
    resSupport_zero_of_excision f (openInclusion U B) (openInclusion W D' ≫ j) ?_ a hb'⟩
  · rw [range_openInclusion]
    exact hB
  · apply ht.mono
    rw [range_openInclusion]
    exact Set.inter_subset_inter_right _ h

private theorem exists_vanishing_at_generic
    (ih : ∀ {T : X.Etale} [NoetherianSpace T.left] (b : cohomology T F n),
      ∃ D : T.left.Opens, res F (openInclusion T D) n b = 0 ∧
        ∀ z : T.left, z ∉ D → n ≤ coheight z)
    [NoetherianSpace U.left] (f : V ⟶ U) [IsOpenImmersion f.left]
    (z : U.left) (hz : z ∉ Set.range f.left) (hc : coheight z < (n : ℕ∞) + 1)
    (a : supported f F (n + 1)) : ∃ x ∉ Set.range f.left, VanishesAt f x a := by
  obtain ⟨x, hx, hxz, D, hd, h⟩ := exists_generic_open_of_closed
    f.left.isOpenEmbedding.isOpen_range.isClosed_compl hz
  let j := openInclusion U D
  have : IsOpenImmersion j.left := openInclusion_isOpenImmersion U D
  have hr : Set.range j.left = (D : Set U.left) := range_openInclusion U D
  obtain ⟨y, hy⟩ : x ∈ Set.range j.left := hr.symm ▸ hd
  have : IsOpenImmersion (pullback.snd f j).left := open_pullback_snd f j
  refine ⟨j.left y, hy.symm ▸ hx, VanishesAt.of_open f j a
    (vanishesAt_generic_step ih _ _ ?_ ?_ ?_ _)⟩
  · rw [mem_range_pullback_snd, hy]
    exact hx
  · have e : coheight (j.left y) = coheight y := coheight_eq_of_etale j.left y
    rw [← e, hy]
    exact lt_of_le_of_lt (coheight_anti (show z ≤ x from hxz)) hc
  · rw [j.left.isOpenEmbedding.isEmbedding.closure_eq_preimage_closure_image,
      Set.image_singleton, hy]
    intro w hw
    exact h ⟨fun he => hw ((mem_range_pullback_snd f j w).mpr he), hr ▸ Set.mem_range_self w⟩

/-- Every Nisnevich class in degree `n` comes from a closed support of
codimension at least `n`. This holds for all abelian sheaves. -/
theorem exists_vanishing_open_of_codimension (n : ℕ) [NoetherianSpace U.left]
    (a : cohomology U F n) :
    ∃ D : U.left.Opens, res F (openInclusion U D) n a = 0 ∧
      ∀ z : U.left, z ∉ D → n ≤ coheight z := by
  induction n generalizing U with
  | zero => exact ⟨⊥, res_empty a, fun _ _ => Nat.cast_zero.le.trans zero_le⟩
  | succ n ih =>
    obtain ⟨D, hd, hm⟩ := exists_maximal_vanishing_open a
    refine ⟨D, hd, fun z hz => ?_⟩
    rw [Nat.cast_succ]
    by_contra! hc
    obtain ⟨b, hb⟩ := (res_eq_zero_iff (openInclusion U D) a).mp hd
    obtain ⟨x, hx, h⟩ := exists_vanishing_at_generic ih (openInclusion U D) z
      (by rw [range_openInclusion]; exact hz) hc b
    rw [range_openInclusion] at hx
    obtain ⟨B, hB, he⟩ := exists_larger_vanishing_open D b hx h
    rw [hb] at he
    exact hm B hB he

/-- Local supported classes in degrees strictly above the codimension
vanish at the generic point of the support. -/
theorem vanishesAt_above_codimension (f : V ⟶ U) [IsOpenImmersion f.left]
    (x : U.left) (hx : x ∉ Set.range f.left) (hc : coheight x < (n : ℕ∞))
    (h : (Set.range f.left)ᶜ ⊆ closure {x}) (a : supported f F n) :
    VanishesAt f x a := by
  cases n with
  | zero =>
    rw [Nat.cast_zero] at hc
    exact (hc.not_ge zero_le).elim
  | succ n =>
    rw [Nat.cast_succ] at hc
    exact vanishesAt_generic_step (fun {_} _ => exists_vanishing_open_of_codimension n)
      f x hx hc h a

end AlgebraicGeometry.Scheme.Nisnevich
