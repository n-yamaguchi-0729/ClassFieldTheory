/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBranchChartPoint

/-! # The étale pullback chart meets every upper branch over the chosen point -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing Additive

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X Y : Scheme.{u}}

open Stacks.Chow

attribute [local instance] isIntegral_integralComponentAt

namespace NormalizedComponent

variable {p : X} {q : Y}

open CategoryTheory.Limits

variable {A : NormalizedComponent p} {f : Y ⟶ X} {s : A.scheme} {y : Y}

namespace Chart

variable (c : A.Chart f s y)

theorem covers_of_pullback {P W : Scheme.{u}} (i : P ⟶ Y) [IsOpenImmersion i]
    {a : W ⟶ P} {b : W ⟶ A.scheme}
    (sq : IsPullback a b (i ≫ f) A.inclusion)
    (d : c.scheme ⟶ W) [IsOpenImmersion d]
    (ha : d ≫ a ≫ i = c.ambient) (hb : d ≫ b = c.base)
    (h : UniqueFieldLifts b {s}) : c.Covers := by
  intro q B e t ht hs
  let T := pullback B.inclusion i
  let j : T ⟶ B.scheme := pullback.fst _ _
  let v : T ⟶ P := pullback.snd _ _
  have hj : j ≫ B.inclusion = v ≫ i := pullback.condition
  have hv : v ≫ i ≫ f = (j ≫ A.map B f e) ≫ A.inclusion := by
    rw [Category.assoc, map_inclusion, ← Category.assoc, ← hj, Category.assoc]
  let k : T ⟶ W := sq.lift v (j ≫ A.map B f e) hv
  have hka : k ≫ a = v := sq.lift_fst _ _ _
  have hkb : k ≫ b = j ≫ A.map B f e := sq.lift_snd _ _ _
  have ho : B.inclusion t = i (a (d c.centre)) :=
    ht.trans (c.ambient_centre.symm.trans
      (congrArg (fun r : c.scheme ⟶ Y => r c.centre) ha).symm)
  obtain ⟨z, hz, _⟩ := Pullback.exists_preimage_pullback t _ ho
  have he : k z = d c.centre := by
    apply h.existsUnique_over.unique
    · exact (congrArg (fun r : T ⟶ A.scheme => r z) hkb).trans
        ((congrArg (A.map B f e) hz).trans hs)
    · exact (congrArg (fun r : c.scheme ⟶ A.scheme => r c.centre) hb).trans c.base_centre
  obtain ⟨w, hw, hl⟩ := Pullback.exists_preimage_pullback z c.centre he
  let D := pullback k d
  let u : D ⟶ T := pullback.fst _ _
  let l : D ⟶ c.scheme := pullback.snd _ _
  have hu : u ≫ k = l ≫ d := pullback.condition
  have : Nonempty D := ⟨w⟩
  have : IsOpenImmersion (u ≫ j) := by unfold u j; infer_instance
  refine ⟨D, u ≫ j, l, w, isIntegral_of_isOpenImmersion (u ≫ j), inferInstance,
    (congrArg j hw).trans hz, hl, ?_, ?_⟩
  · rw [← ha, ← Category.assoc, ← hu, Category.assoc, ← Category.assoc k, hka,
      Category.assoc, hj]
  · rw [← hb, ← Category.assoc, ← hu, Category.assoc, hkb, Category.assoc]

end Chart

end NormalizedComponent

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
