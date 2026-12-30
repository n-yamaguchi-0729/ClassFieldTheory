/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.InertDescent

/-! # Splitting tests on all finite-field points

Over a normal connected scheme in the arithmetic category, an open
normal subgroup is determined by these tests. Keeping all finite
extensions of the residue fields makes pullback strictly functorial.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.ProC.OpenNormalSubgroup

namespace AlgebraicGeometry.FiniteEtale

/-- A predicate on points with finite residue-field extensions. The
curve conditions needed for covering data are imposed separately. -/
structure SplittingRule (X : Scheme.{u}) where
  /-- Complete splitting over the specified point. -/
  splits : ∀ {F : Type u} [Field F] [Finite F], (Spec (.of F) ⟶ X) → Prop

namespace SplittingRule

variable {X Y T : Scheme.{u}} {Ω L E : Type u}
    [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L] [Field E] [Finite E]

variable (D : SplittingRule X)

/-- Pullback along any scheme morphism. -/
def pull (i : Y ⟶ X) : SplittingRule Y where
  splits y := D.splits (y ≫ i)

@[simp]
theorem pull_splits (i : Y ⟶ X) (y : Spec (.of E) ⟶ Y) :
    (D.pull i).splits y ↔ D.splits (y ≫ i) := Iff.rfl

@[simp]
theorem pull_id : D.pull (𝟙 X) = D := by
  cases D
  simp only [pull, Category.comp_id]

theorem pull_comp (i : Y ⟶ X) (j : T ⟶ Y) :
    (D.pull i).pull j = D.pull (j ≫ i) := by
  simp only [pull, Category.assoc]

/-- Every finite-field point splits, including points after extension. -/
def Trivial : Prop :=
  ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X), D.splits x

variable [IsIntegral X] {z : Spec (.of Ω) ⟶ X}

/-- A finite quotient trivializes the rule if splitting in the quotient suffices. -/
def KilledBy (N : OpenNormalSubgroup π₁ᵉᵗ(z)) : Prop :=
  ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X) {g : π₁ᵉᵗ(z)},
    IsFieldFrobenius z x g → g ∈ N → D.splits x

/-- Exact agreement with an open normal subgroup at all points. -/
def Fits (N : OpenNormalSubgroup π₁ᵉᵗ(z)) : Prop :=
  ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X) {g : π₁ᵉᵗ(z)},
    IsFieldFrobenius z x g → (g ∈ N ↔ D.splits x)

/-- Existence of a realization with prescribed base point. -/
def Effective (z : Spec (.of Ω) ⟶ X) : Prop :=
  ∃ N : OpenNormalSubgroup π₁ᵉᵗ(z), D.Fits N

variable {D} {N M : OpenNormalSubgroup π₁ᵉᵗ(z)}

theorem Fits.killedBy (h : D.Fits N) : D.KilledBy N :=
  fun x _ hg => (h x hg).mp

theorem Fits.le (h : D.Fits N) (hd : Dense (fieldFrobeniusElements z)) (hm : D.KilledBy M) :
    M ≤ N := by
  apply openNormal_le_of_frobenius hd
  rintro g ⟨F, _, _, x, hg⟩ hM
  exact (h x hg).mpr (hm x hg hM)

theorem Fits.unique (h : D.Fits N) (hd : Dense (fieldFrobeniusElements z)) (hm : D.Fits M) :
    N = M :=
  le_antisymm (hm.le hd h.killedBy) (h.le hd hm.killedBy)

theorem Fits.pull [IsIntegral Y] (h : D.Fits N) (i : Y ⟶ X) (y : Spec (.of L) ⟶ Y)
    (s : fiber (y ≫ i) ≅ fiber z) : (D.pull i).Fits (coverSubgroup N i y s) := by
  intro F _ _ x g hg
  exact h (x ≫ i) ((hg.map i).conjAut z s)

theorem KilledBy.pull [IsIntegral Y] (h : D.KilledBy N) (i : Y ⟶ X) (y : Spec (.of L) ⟶ Y)
    (s : fiber (y ≫ i) ≅ fiber z) : (D.pull i).KilledBy (coverSubgroup N i y s) := by
  intro F _ _ x g hg
  exact h (x ≫ i) ((hg.map i).conjAut z s)

theorem Effective.pull [IsIntegral Y] (h : D.Effective z)
    (i : Y ⟶ X) (y : Spec (.of L) ⟶ Y) : (D.pull i).Effective y := by
  obtain ⟨N, hn⟩ := h
  exact ⟨_, hn.pull i y (nonempty_fiber_iso (y ≫ i) z).some⟩

theorem Fits.splits_iff (h : D.Fits N) (x : Spec (.of E) ⟶ X)
    (s : fiber (Spec.algebraMap E (SeparableClosure E) ≫ x) ≅ fiber z) :
    D.splits x ↔ splitsAt (pointSubgroup N x s) := by
  obtain ⟨g, hg⟩ := exists_fieldFrobenius z x
  exact (h x hg).symm.trans (hg.mem_iff_splitsAt N (fun a => pointSubgroup_path N _ a s))

end SplittingRule

end AlgebraicGeometry.FiniteEtale
