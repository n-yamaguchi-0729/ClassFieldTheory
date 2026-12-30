/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.SplittingRule
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CanonicalPointedMaps
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenSquareCharacterDescent

/-! # Descent of splitting tests through surjections on fundamental groups -/

public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory
open ProCGroups.ProC.OpenNormalSubgroup

namespace AlgebraicGeometry.FiniteEtale

namespace SplittingRule

variable {X Y T : Scheme.{u}} {Ω L E : Type u}
    [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L] [Field E] [Finite E]

variable {D : SplittingRule X}

variable [IsIntegral X] {z : Spec (.of Ω) ⟶ X}

theorem Effective.repoint (h : D.Effective z) (y : Spec (.of L) ⟶ X) :
    D.Effective y := by
  have he := h.pull (𝟙 X) y
  rwa [pull_id] at he

theorem Trivial.effective (h : D.Trivial) (y : Spec (.of L) ⟶ X) : D.Effective y :=
  ⟨⊤, fun x _ _ => iff_of_true (show _ ∈ (⊤ : OpenNormalSubgroup π₁ᵉᵗ(y)) from trivial) (h x)⟩

theorem Fits.top_iff {N : OpenNormalSubgroup π₁ᵉᵗ(z)}
    (h : D.Fits N) (hd : Dense (fieldFrobeniusElements z)) : N = ⊤ ↔ D.Trivial := by
  constructor
  · rintro rfl F _ _ x
    obtain ⟨a, ha⟩ := exists_fieldFrobenius z x
    exact (h x ha).mp trivial
  · intro ht
    exact h.unique hd (fun x _ _ => iff_of_true trivial (ht x))

variable [IsIntegral Y]

theorem Fits.restrict_ker (i : Y ⟶ X) (y : Spec (.of Ω) ⟶ Y)
    {N : OpenNormalSubgroup π₁ᵉᵗ(y ≫ i)} (h : D.Fits N) :
    (D.pull i).Fits (ker ((quotientProj N).comp (fundamentalGroupHom i y))) := by
  intro F _ _ x a ha
  exact quotientProj_eq_one_iff.trans (h (x ≫ i) (ha.map i))

variable {A : Type v} [Group A] [TopologicalSpace A] [DiscreteTopology A]

/-- If a discrete representation extends the one on an open, its
splitting tests already agree on all points factoring through that open. -/
theorem fits_on_open (i : Y ⟶ X) [IsOpenImmersion i] (y : Spec (.of Ω) ⟶ Y)
    (hy : y ≫ i = z) (χ : π₁ᵉᵗ(z) →ₜ* A)
    (h : (D.pull i).Fits (ker (χ.comp (pointedFundamentalGroupHom i y z hy))))
    (x : Spec (.of E) ⟶ X) {g : π₁ᵉᵗ(z)} (hx : Set.range x ⊆ Set.range i)
    (hg : IsFieldFrobenius z x g) : g ∈ ker χ ↔ D.splits x := by
  subst z
  let b := IsOpenImmersion.lift i x hx
  have hb : b ≫ i = x := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨a, ha⟩ := exists_fieldFrobenius y b
  have he := ha.map i
  have ht := h b ha
  rw [pull_splits, hb] at ht
  rw [hb] at he
  exact (hg.mem_iff he (ker χ)).trans ht

/-- If a second map on Y has the same splitting tests and factors
through π₁(X), the first map factors as well. This descends an entire
finite representation without abelianizing it. -/
theorem descend_of_same_tests [IsNormalIntegral X] [IsLocallyNoetherian X]
    (i : Y ⟶ X) [IsOpenImmersion i] (y : Spec (.of Ω) ⟶ Y)
    (hd : Dense (fieldFrobeniusElements y)) {N : OpenNormalSubgroup π₁ᵉᵗ(y ≫ i)}
    (hn : D.Fits N) (χ : π₁ᵉᵗ(y) →ₜ* A) (hχ : (D.pull i).Fits (ker χ)) :
    ∃ ψ : π₁ᵉᵗ(y ≫ i) →ₜ* A, ψ.comp (fundamentalGroupHom i y) = χ := by
  have he := Fits.unique hχ hd (Fits.restrict_ker i y hn)
  apply EtaleFundamentalGroups.exists_character_descent_of_compactification_kernel i y χ
  intro g hg
  change g ∈ ker χ
  rw [he]
  change quotientProj N (fundamentalGroupHom i y g) = 1
  rw [show fundamentalGroupHom i y g = 1 from hg, map_one]

end SplittingRule

end AlgebraicGeometry.FiniteEtale
