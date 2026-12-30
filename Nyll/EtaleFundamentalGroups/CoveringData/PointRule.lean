/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.SplittingRule
public import Nyll.EtaleFundamentalGroups.Frobenius.Smooth

/-! # Recovering the point subgroups from splitting over finite fields -/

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

/-- All extensions of a finite-field point have their splitting
governed by a single open normal subgroup of its fundamental group. -/
def HasPoints (D : SplittingRule X) : Prop :=
  ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X), (D.pull x).Effective (ξ₀ F)

theorem HasPoints.pull (h : D.HasPoints) (i : Y ⟶ X) : (D.pull i).HasPoints := by
  intro F _ _ x
  rw [pull_comp]
  exact h (x ≫ i)

/-- The unique point subgroup, on the actual fundamental group of the field. -/
def HasPoints.atPoint (h : D.HasPoints) (x : Spec (.of E) ⟶ X) :
    OpenNormalSubgroup π₁ᵉᵗ(ξ₀ E) := (h x).choose

theorem HasPoints.fits (h : D.HasPoints) (x : Spec (.of E) ⟶ X) :
    (D.pull x).Fits (h.atPoint x) := (h x).choose_spec

theorem HasPoints.splits_iff (h : D.HasPoints) (x : Spec (.of E) ⟶ X)
    {g : π₁ᵉᵗ(ξ₀ E)} (hg : IsFieldFrobenius (ξ₀ E) (𝟙 _) g) :
    D.splits x ↔ g ∈ h.atPoint x := by
  simpa only [pull_splits, Category.id_comp] using (h.fits x (𝟙 _) hg).symm

theorem HasPoints.extension_iff (h : D.HasPoints) (x : Spec (.of E) ⟶ X)
    {g : π₁ᵉᵗ(ξ₀ E)} (hg : IsFieldFrobenius (ξ₀ E) (𝟙 _) g)
    (F : Type u) [Field F] [Finite F] [Algebra E F] :
    D.splits (Spec.algebraMap E F ≫ x) ↔ g ^ Module.finrank E F ∈ h.atPoint x := by
  simpa only [pull_splits, Category.comp_id] using
    (h.fits x _ (hg.extension F)).symm

variable [IsIntegral Y] {y : Spec (.of L) ⟶ Y} {N : OpenNormalSubgroup π₁ᵉᵗ(y)}

theorem HasPoints.compat (h : D.HasPoints) (i : Y ⟶ X) (hn : (D.pull i).Fits N)
    (x : Spec (.of E) ⟶ Y) (s : fiber ((ξ₀ E) ≫ x) ≅ fiber y) :
    coverSubgroup N x (ξ₀ E) s = h.atPoint (x ≫ i) := by
  have hm : ((D.pull i).pull x).Fits (coverSubgroup N x (ξ₀ E) s) := hn.pull x (ξ₀ E) s
  rw [pull_comp] at hm
  exact Fits.unique hm (dense_fieldFrobeniusElements_smooth (𝟙 _) (ξ₀ E)) (h.fits _)

/-- The corresponding subgroup of the absolute Galois group. -/
def HasPoints.absolute (h : D.HasPoints) (x : Spec (.of E) ⟶ X) :
    OpenNormalSubgroup Gal(SeparableClosure E/E) :=
  pointSubgroup (h.atPoint x) (𝟙 _) (eqToIso (by rw [Category.comp_id]))

theorem HasPoints.absolute_compat (h : D.HasPoints) (i : Y ⟶ X) (hn : (D.pull i).Fits N)
    (x : Spec (.of E) ⟶ Y) (s : fiber ((ξ₀ E) ≫ x) ≅ fiber y) :
    pointSubgroup N x s = h.absolute (x ≫ i) := by
  let t : fiber ((ξ₀ E) ≫ 𝟙 _) ≅ fiber (ξ₀ E) := eqToIso (by rw [Category.comp_id])
  unfold HasPoints.absolute
  rw [← h.compat i hn x s, ← pointSubgroup_comp N x (ξ₀ E) s (𝟙 _) t
    (eqToIso (by rw [Category.id_comp]) ≪≫ s)]
  have he {a b : Spec (.of E) ⟶ Y} (hab : a = b)
      (u : fiber ((ξ₀ E) ≫ a) ≅ fiber y) (v : fiber ((ξ₀ E) ≫ b) ≅ fiber y) :
      pointSubgroup N a u = pointSubgroup N b v := by
    subst b
    exact pointSubgroup_path _ _ _ _
  exact he (Category.id_comp x).symm _ _

variable [IsIntegral X] {z : Spec (.of Ω) ⟶ X} {M : OpenNormalSubgroup π₁ᵉᵗ(z)}

theorem Fits.hasPoints (h : D.Fits M) : D.HasPoints :=
  fun x => Effective.pull (D := D) (z := z) ⟨M, h⟩ x _

theorem Fits.atPoint (h : D.Fits M) (hp : D.HasPoints) (x : Spec (.of E) ⟶ X)
    (s : fiber ((ξ₀ E) ≫ x) ≅ fiber z) :
    coverSubgroup M x (ξ₀ E) s = hp.atPoint x :=
  Fits.unique (h.pull x (ξ₀ E) s) (dense_fieldFrobeniusElements_smooth (𝟙 _) (ξ₀ E)) (hp.fits x)

theorem fits_iff_points (hp : D.HasPoints) :
    D.Fits M ↔ ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X)
      (s : fiber ((ξ₀ F) ≫ x) ≅ fiber z), coverSubgroup M x (ξ₀ F) s = hp.atPoint x := by
  refine ⟨fun h _ _ _ x s => h.atPoint hp x s, ?_⟩
  intro h F _ _ x g hg
  obtain ⟨a, ha⟩ := exists_fieldFrobenius (ξ₀ F) (𝟙 _)
  let s := (nonempty_fiber_iso ((ξ₀ F) ≫ x) z).some
  rw [hp.splits_iff x ha, ← h x s]
  have hx := (ha.map x).conjAut z s
  rw [Category.id_comp] at hx
  exact hg.mem_iff hx M

end SplittingRule

end AlgebraicGeometry.FiniteEtale
