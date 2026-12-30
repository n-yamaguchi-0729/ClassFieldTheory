/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRelativeField
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Dominant

/-! # Pullback of relative Milnor symbols to a branch

The source need not be normal. A birational map gives a surjection to
the quotient on each branch, by transporting the same rational symbol.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (I : X.IdealSheafData) (f : Y ⟶ X) (hf : DenseRange f)
    (x : X) (y : Y) (he : f y = x) {d : ℕ}

include hf in
theorem comap_avoids_generic (hi : genericPoint X ∉ I.support) :
    genericPoint Y ∉ (I.comap f).support := by
  rw [IdealSheafData.support_comap]
  change f (genericPoint Y) ∉ I.support
  rwa [f.map_genericPoint_of_denseRange hf]

/-- Passage from the singular symbol quotient to a single branch. -/
def branchSymbolMap (d : ℕ) :
    K X.functionField d ⧸ stalkCongruence I x d →+
      K Y.functionField d ⧸ stalkCongruence (I.comap f) y d :=
  QuotientAddGroup.map _ _ (RingMilnor.map (f.denseFieldMap hf) d) (by
    intro a ha
    apply map_mem_stalkCongruence I f hf y
    rwa [he])

theorem branchSymbolMap_mk (a : K X.functionField d) :
    branchSymbolMap I f hf x y he d (QuotientAddGroup.mk a) =
      QuotientAddGroup.mk (RingMilnor.map (f.denseFieldMap hf) d a) := rfl

theorem denseFieldMap_bijective_of_birational (hb : IsBirational f) :
    Function.Bijective (f.denseFieldMap hf) := by
  have := hb.isIso_stalkMap (genericPoint Y) (by rw [genericPoints_eq_singleton]; rfl)
  exact ConcreteCategory.bijective_of_isIso
    ((X.presheaf.stalkCongr
      (Inseparable.of_eq (f.map_genericPoint_of_denseRange hf).symm)).hom ≫
      f.stalkMap (genericPoint Y))

theorem branchSymbolMap_surjective (hb : IsBirational f) (d : ℕ) :
    Function.Surjective (branchSymbolMap I f hf x y he d) := by
  intro a
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ a
  obtain ⟨b, rfl⟩ := (map_bijective d (f.denseFieldMap hf)
    (denseFieldMap_bijective_of_birational f hf hb)).surjective a
  exact ⟨QuotientAddGroup.mk b, rfl⟩

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
