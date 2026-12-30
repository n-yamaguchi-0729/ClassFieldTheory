/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.PrimaryBound
public import Nyll.SchemeTheory.Morphisms.FrobeniusIteration

/-! # The splitting rule is invariant under Frobenius powers -/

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

local notation "ξ₀" F:max => Spec.algebraMap F (SeparableClosure F)

theorem HasPoints.splits_specIso {F : Type u} [Field F] [Finite F]
    (h : D.HasPoints) (x : Spec (.of E) ⟶ X) (a : Spec (.of F) ⟶ Spec (.of E))
    (ha : Function.Bijective (Spec.preimage a).hom) : D.splits (a ≫ x) ↔ D.splits x := by
  let : Algebra E F := (Spec.preimage a).hom.toAlgebra
  have hf : Module.finrank E F = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr ha
  have he : Spec.algebraMap E F = a := Spec.map_preimage _
  obtain ⟨g, hg⟩ := exists_fieldFrobenius (ξ₀ E) (𝟙 _)
  rw [← he, h.extension_iff x hg F, hf, pow_one, h.splits_iff x hg]

theorem HasPoints.frobenius {k : Type u} [Field k] [Fintype k] (h : D.HasPoints)
    (q : X ⟶ Spec (.of k)) (n : ℕ) : D.pull (q.frobeniusPower n) = D := by
  change SplittingRule.mk (@(D.pull (q.frobeniusPower n)).splits) = SplittingRule.mk (@D.splits)
  apply congrArg SplittingRule.mk
  funext F i j x
  apply propext
  rw [pull_splits, ← Scheme.Hom.frobeniusPower_naturality (x ≫ q) q x]
  exact h.splits_specIso x _ (Finite.injective_iff_bijective.mp (RingHom.injective _))

end SplittingRule

end AlgebraicGeometry.FiniteEtale
