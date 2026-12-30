/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.GenericLift
public import Nyll.SchemeTheory.Nisnevich.OpenRestriction

import Mathlib.AlgebraicGeometry.SpreadingOut

/-! # Nisnevich coverings contain a Zariski neighbourhood at a generic point

We allow the integral scheme to be an arbitrary test object of the
ambient site. Lifting the generic field point and spreading out gives
a neighbourhood over which the covering sieve contains every arrow. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open CategoryTheory.Sheaf.Support
open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)

namespace AlgebraicGeometry.Scheme.Nisnevich

open TopologicalSpace

variable {X Y : Scheme.{u}} [IsIntegral Y]

theorem covering_contains_open {T : X.Etale} (j : T.left ⟶ Y) [IsOpenImmersion j]
    (hj : genericPoint Y ∈ Set.range j) (S : Sieve T) (hS : S ∈ X.smallNisnevichTopology T) :
    ∃ (W : Y.Opens) (_ : genericPoint Y ∈ W),
      ∀ {A : X.Etale} (q : A ⟶ T), Set.range (q.left ≫ j) ⊆ W → S q := by
  let x := Y.fromSpecStalk (genericPoint Y)
  have hx : Set.range x ⊆ Set.range j := by
    rw [show x = Y.fromSpecStalk (genericPoint Y) from rfl, Y.range_fromSpecStalk]
    exact fun _ h => Specializes.mem_open h j.isOpenEmbedding.isOpen_range hj
  let p := IsOpenImmersion.lift j x hx
  obtain ⟨V, g, hg, y, hy⟩ := hS (show Spec (.of Y.functionField) ⟶ T.left from p)
  have : Etale g.left := by
    have : Etale (g.left ≫ T.hom) := by
      rw [show g.left ≫ T.hom = V.hom from MorphismProperty.Over.w g]
      infer_instance
    exact Etale.of_comp _ T.hom
  have he : y ≫ g.left ≫ j = Y.fromSpecStalk (genericPoint Y) ≫ 𝟙 Y := by
    rw [← Category.assoc, hy, Category.comp_id]
    exact IsOpenImmersion.lift_fac j x hx
  obtain ⟨W, hw, i, _, hi⟩ := spread_out_of_isGermInjective' (𝟙 Y) (g.left ≫ j) y he
  refine ⟨W, hw, ?_⟩
  intro A q hq
  let k := IsOpenImmersion.lift W.ι (q.left ≫ j) (by rw [Opens.range_ι]; exact hq)
  have hk : k ≫ W.ι = q.left ≫ j := IsOpenImmersion.lift_fac _ _ _
  have hk' : (k ≫ i) ≫ g.left = q.left := by
    apply (cancel_mono j).mp
    rw [Category.assoc, Category.assoc, hi, Category.comp_id, hk]
  let r : A ⟶ V := MorphismProperty.Over.homMk (k ≫ i) (by
    rw [← MorphismProperty.Over.w g, ← Category.assoc, hk', MorphismProperty.Over.w q])
  have hr : r ≫ g = q := MorphismProperty.Over.Hom.ext hk'
  rw [← hr]
  exact S.downward_closed hg r

theorem covering_contains_testMap [IsIntegral X] {U : X.Opens} (h : genericPoint X ∈ U)
    (S : Sieve (testObj U)) (hS : S ∈ X.smallNisnevichTopology (testObj U)) :
    ∃ (V : X.Opens) (_ : genericPoint X ∈ V) (i : V ≤ U), S (testMap i) := by
  obtain ⟨W, hw, hs⟩ := covering_contains_open U.ι (by rw [Opens.range_ι]; exact h) S hS
  refine ⟨W ⊓ U, ⟨hw, h⟩, inf_le_right, hs _ ?_⟩
  change Set.range (X.homOfLE (inf_le_right : W ⊓ U ≤ U) ≫ U.ι) ⊆ W
  rw [X.homOfLE_ι, Opens.range_ι]
  exact inf_le_left

theorem covering_contains_testMap_over (p : Y ⟶ X) [Etale p]
    {U : Y.Opens} (h : genericPoint Y ∈ U)
    (S : Sieve ((smallEtaleCompose p).obj (testObj U)))
    (hS : S ∈ X.smallNisnevichTopology ((smallEtaleCompose p).obj (testObj U))) :
    ∃ (V : Y.Opens) (_ : genericPoint Y ∈ V) (i : V ≤ U),
      S ((smallEtaleCompose p).map (testMap i)) := by
  have hj : genericPoint Y ∈ Set.range U.ι := by rw [Opens.range_ι]; exact h
  obtain ⟨W, hw, hs⟩ := @covering_contains_open X Y _ ((smallEtaleCompose p).obj (testObj U))
    U.ι (inferInstanceAs (IsOpenImmersion U.ι)) hj S hS
  refine ⟨W ⊓ U, ⟨hw, h⟩, inf_le_right, hs _ ?_⟩
  change Set.range (Y.homOfLE (inf_le_right : W ⊓ U ≤ U) ≫ U.ι) ⊆ W
  rw [Y.homOfLE_ι, Opens.range_ι]
  exact inf_le_left

end AlgebraicGeometry.Scheme.Nisnevich
