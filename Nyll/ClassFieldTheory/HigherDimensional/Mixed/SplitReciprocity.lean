/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.RootedChart
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SectionImage
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SplitExponent
import Nyll.ProCGroups.Abelian.FiniteCharacterRange

/-! # Arithmetic reciprocity for a split open curve family -/

public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open ProCGroups.Abelian

variable {S Y A : Scheme.{u}} [IsIntegral S] [IsAffine S] [IsIntegral Y] [IsIntegral A]
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [QuasiCompact r]
    [IsSeparated r] [IsDominant r] (hS : IsRegular S)
    (f : Y ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ Y) [IsOpenImmersion j] [QuasiCompact j] (hb : HasSplitBoundary f j)
    (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 S)
    (ih : EtaleReciprocity r)

include hS hb hs ih in
omit [IsIntegral Y] [IsIntegral A] in
/-- Kill a primary character on the section and invert the prime.
The split exponent bound then applies on this new base. -/
theorem etaleTrivial_of_split_primary
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (θ : Classes (j ≫ f ≫ r) →+ T) (hθ : Continuous θ)
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hp : ∀ a, ∃ m : ℕ, ℓ ^ m • θ a = 0) :
    EtaleTrivial (j ≫ f ≫ r) θ := by
  have := isNormal_of_isRegular _ hS
  have : LocallyOfFiniteType (s ≫ j ≫ f) := by rw [hs]; infer_instance
  have := locallyOfFiniteType_of_comp s (j ≫ f)
  let z := S.algClosedPointHom (Classical.arbitrary S)
  obtain ⟨B, b, _, _, _, hu, hσ⟩ := ArithmeticSequence.exists_trivial_base
    r (j ≫ f ≫ r) θ (ih.base r z) s hθ hℓ.ne_zero
  have : IsDominant b := ⟨b.isOpenMap.isOpen_range.dense (Set.range_nonempty b)⟩
  have hB := isRegular_of_smooth b inferInstance hS
  let g := pullback.snd f b
  let i := pullback.fst f b
  let l := pullback.snd j i
  let e := pullback.fst j i
  have sq : IsPullback i g f b := .of_hasPullback _ _
  obtain ⟨_, _, t, ht₁, ht₂⟩ := exists_integral_pointed_lift f j sq (b ≫ s)
    (by rw [Category.assoc, hs, Category.comp_id])
  have hb' := hb.change sq (IsPullback.of_hasPullback j i)
  let ψ := θ.comp (mapClasses (l ≫ g ≫ b ≫ r) (j ≫ f ≫ r) e)
  have hc : Continuous ψ := hθ.comp (continuous_mapClasses _ _ _)
  have hp' (a) : ∃ m : ℕ, ℓ ^ m • ψ a = 0 := hp _
  have hσ' {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ B) :
      ψ (fieldClass (l ≫ g ≫ b ≫ r) (w ≫ t)) = 0 := by
    unfold ψ
    rw [AddMonoidHom.comp_apply, mapClasses_fieldClass, Category.assoc,
      show t ≫ e = b ≫ s from ht₂]
    exact hσ w
  obtain ⟨m, hm⟩ := exists_split_exponent (b ≫ r) g l t ht₁ ht ψ hp' hσ' hB hu hℓ hc hb'
  have hn : IsUnit (↑(ℓ ^ m) : Γ(B, ⊤)) := by rw [Nat.cast_pow]; exact hu.pow _
  exact EtaleTrivial.of_map (l ≫ g ≫ b ≫ r) (j ≫ f ≫ r) θ e
    (etaleTrivial_of_split_exponent (b ≫ r) g l ht ψ hc hn hm hB (ih.change r b) hb')

include hS hb hs ih in
/-- The section supplies openness. Interpolation of primary characters
supplies the full correspondence, with no exponent in the statement. -/
theorem arithmeticSequence_of_split_family
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ A) :
    ArithmeticSequence (j ≫ f ≫ r) z := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsDominant (j ≫ f) :=
    ⟨(j ≫ f).isOpenMap.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsDominant (j ≫ f ≫ r) := by rw [← Category.assoc]; infer_instance
  have hA := isRegular_of_smooth (j ≫ f) inferInstance hS
  have := isNormal_of_isRegular _ hA
  let y := S.algClosedPointHom (Classical.arbitrary S)
  apply arithmeticSequence_of_primary (j ≫ f ≫ r) z
    (OpenImage.of_splitFamily r hS f j hb s hs y z (ih.base r y))
  intro ℓ hℓ χ hp hc
  let : TopologicalSpace (AddCircle (1 : ℚ)) := ⊥
  have : DiscreteTopology (AddCircle (1 : ℚ)) := ⟨rfl⟩
  apply interpolates_of_etaleTrivial (j ≫ f ≫ r) hA χ hc
  exact etaleTrivial_of_split_primary r hS f j hb s hs ih isAddTorsion_rationalCircle χ hc hℓ hp

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
