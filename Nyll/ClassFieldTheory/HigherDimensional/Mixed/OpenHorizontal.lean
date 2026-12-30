/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SectionImage
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.NormalizedClosure
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveTameness
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ArithmeticReciprocity

/-! # Horizontal curves with open abelian image -/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [IsSeparated p] [QuasiCompact p]
    {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    (z : Spec (.of Ω) ⟶ X) (y : Spec (.of L) ⟶ Y)

local notation "π" => abelianFundamentalGroupHom

/-- The image is computed on the normalization of an actual closed curve. -/
@[expose] def HasOpenHorizontal : Prop :=
  ∃ C : ClosedCurve p, IsDominant C.base ∧
    IsOpen (Set.range (π C.model.generic C.inclusion z))

theorem hasOpenHorizontal_of_test (m : CurveModel Y)
    (i : Y ⟶ X) [LocallyOfFiniteType i] [LocallyQuasiFinite i] [QuasiCompact i]
    [IsDominant (i ≫ p)] (ho : IsOpen (Set.range (π y i z))) :
    HasOpenHorizontal p z := by
  obtain ⟨C, b, _, _, he⟩ := exists_normalized_closure m p i
  have : IsDominant (b ≫ C.base) := by
    rw [ClosedCurve.base, ← Category.assoc, he]
    infer_instance
  exact ⟨C, IsDominant.of_comp b C.base,
    isOpen_abelian_range_of_comp C.model.generic y z b C.inclusion (by rwa [he])⟩

theorem HasOpenHorizontal.of_map
    (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (i : Y ⟶ X) [LocallyOfFiniteType i] [LocallyQuasiFinite i] [QuasiCompact i]
    (ho : IsOpen (Set.range (π y i z))) (h : HasOpenHorizontal q y) :
    HasOpenHorizontal p z := by
  obtain ⟨C, hd, hc⟩ := h
  have : IsDominant ((C.inclusion ≫ i) ≫ p) := by
    rw [specULiftZIsTerminal.hom_ext ((C.inclusion ≫ i) ≫ p) C.base]
    exact hd
  exact hasOpenHorizontal_of_test p z C.model.generic C.model _
    (isOpen_abelian_range_comp y C.model.generic z _ i hc ho)

theorem HasOpenHorizontal.of_etale [IsNormal X] (i : Y ⟶ X) [Etale i] [QuasiCompact i]
    [IsSeparated (i ≫ p)] (h : HasOpenHorizontal (i ≫ p) y) :
    HasOpenHorizontal p z := by
  have := p.arithmetic_locallyNoetherian
  have := IsNormalIntegral.of_stalks X (IsNormal.stalk_normal (X := X))
  exact HasOpenHorizontal.of_map p z y (i ≫ p) i (isOpen_abelian_range_etale y z i) h

private def SmoothHorizontal (n : ℕ) : Prop :=
  ∀ {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [SmoothOfRelativeDimension n p] [LocallyOfFiniteType p] [IsSeparated p] [QuasiCompact p]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X),
    HasOpenHorizontal p z

private theorem smoothHorizontal_induction (n : ℕ) : SmoothHorizontal.{u} n := by
  induction n with
  | zero =>
    intro X _ p _ _ _ _ Ω _ _ z
    have : Etale p := (Etale.iff_smoothOfRelativeDimension_zero p).mpr inferInstance
    have := isNormal_of_isRegular _ (isRegular_of_smooth p inferInstance isRegular_spec_uliftInt)
    have := p.arithmetic_dominant
    obtain ⟨F, _, _, j, _⟩ := p.exists_horizontal_open p.arithmetic_dimension_le_one
      p.arithmetic_generic_nonclosed
    have : IsDominant (𝟙 X ≫ p) := by rw [Category.id_comp]; infer_instance
    apply hasOpenHorizontal_of_test p z z (.horizontal F j) (𝟙 X)
    rw [abelianFundamentalGroupHom_id]
    change IsOpen (Set.range (id : TopologicalAbelianization π₁ᵉᵗ(z) → _))
    rw [Set.range_id]
    exact isOpen_univ
  | succ n ih =>
    intro X _ p _ _ _ _ Ω _ _ z
    have : Smooth p := SmoothOfRelativeDimension.smooth (n + 1) p
    have := p.arithmetic_dominant
    have := isNormal_of_isRegular _ (isRegular_of_smooth p inferInstance isRegular_spec_uliftInt)
    obtain ⟨U, S, a, q, r, _, _, _, _, _, _, _, ha, -⟩ :=
      exists_smooth_curve_chart p n (genericPoint X)
    have : Smooth r := SmoothOfRelativeDimension.smooth n r
    have := r.arithmetic_dominant
    have hS := isRegular_of_smooth r inferInstance isRegular_spec_uliftInt
    obtain ⟨D, V, B, e, l, g, b, s, _, _, _, _, _, _, _, _, _, _, _, he, hs, hb⟩ :=
      exists_arithmetic_split_chart r hS q
    have hB := isRegular_of_smooth b inferInstance hS
    have : IsDominant b := ⟨b.isOpenMap.isOpen_range.dense (Set.range_nonempty b)⟩
    have : SmoothOfRelativeDimension n (b ≫ r) := by
      simpa only [zero_add] using smoothOfRelativeDimension_comp 0 n b r
    have : IsClosedImmersion (s ≫ l ≫ g) := by rw [hs]; infer_instance
    have := IsClosedImmersion.of_comp s (l ≫ g)
    let y := V.algClosedPointHom (Classical.arbitrary V)
    let w := B.algClosedPointHom (Classical.arbitrary B)
    have hi : (e ≫ a) ≫ p = l ≫ g ≫ b ≫ r := by
      rw [Category.assoc, ← ha, ← Category.assoc, he, Category.assoc, Category.assoc]
    have : QuasiCompact ((e ≫ a) ≫ p) := by rw [hi]; infer_instance
    have : QuasiCompact (e ≫ a) := QuasiCompact.of_comp (e ≫ a) p
    have : IsSeparated ((e ≫ a) ≫ p) := by rw [hi]; infer_instance
    apply HasOpenHorizontal.of_etale p z y (e ≫ a)
    exact HasOpenHorizontal.of_map _ y w (b ≫ r) s
      (isOpen_abelian_range_section (b ≫ r) hB g l hb s hs w y) (ih _ w)

/-- **Kerz–Schmidt 2.9(i)** in the flat case, with only normality. -/
theorem exists_open_horizontal [IsNormal X] [IsDominant p] : HasOpenHorizontal p z := by
  obtain ⟨U, hx, hu, _⟩ := p.exists_smooth_arithmetic_open
  have : Nonempty U.toScheme := ⟨⟨_, hx⟩⟩
  have : IsAffine U.toScheme := hu
  have := isIntegral_of_isOpenImmersion U.ι
  obtain ⟨n, _⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace (U.ι ≫ p)
  have : QuasiCompact U.ι := QuasiCompact.of_comp U.ι p
  let y := U.toScheme.algClosedPointHom (Classical.arbitrary U.toScheme)
  exact HasOpenHorizontal.of_etale p z y U.ι (smoothHorizontal_induction n (U.ι ≫ p) y)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
