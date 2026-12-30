/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.RuleDescent

/-! # Base-point independent realizability of splitting rules -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.ProC.OpenNormalSubgroup

namespace AlgebraicGeometry.FiniteEtale

namespace SplittingRule

variable {X Y T : Scheme.{u}} {Ω L E : Type u}
    [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L] [Field E] [Finite E]

variable {D : SplittingRule X}

variable [IsIntegral X]

/-- Effectivity for every choice of geometric base point. -/
def Realizable (D : SplittingRule X) : Prop :=
  ∀ (F : Type u) [Field F] [IsSepClosed F] (w : Spec (.of F) ⟶ X), D.Effective w

theorem Effective.realizable {z : Spec (.of Ω) ⟶ X} (h : D.Effective z) :
    D.Realizable := fun _ _ _ y => h.repoint y

theorem Realizable.pull (h : D.Realizable) [IsIntegral Y] (i : Y ⟶ X) :
    (D.pull i).Realizable := fun _ _ _ y => (h _ (y ≫ i)).pull i y

omit [IsIntegral X] in
theorem Realizable.restrict {U : X.Opens} [IsIntegral U.toScheme]
    (h : (D.pull U.ι).Realizable) [IsIntegral Y] (i : Y ⟶ X) (hi : Set.range i ⊆ U) :
    (D.pull i).Realizable := by
  let a := IsOpenImmersion.lift U.ι i (by rwa [Scheme.Opens.range_ι])
  have ha : a ≫ U.ι = i := IsOpenImmersion.lift_fac _ _ _
  rw [← ha, ← pull_comp]
  exact h.pull a

theorem Realizable.of_trivial (h : D.Trivial) : D.Realizable :=
  fun _ _ _ y => Trivial.effective h y

end SplittingRule

end AlgebraicGeometry.FiniteEtale
