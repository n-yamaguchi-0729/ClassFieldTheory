/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenClosure

/-! # Open images of normalized curves on normal varieties -/

public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ClassFormation LocalClassFieldTheory

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X D R : Scheme.{u}} [IsIntegral X] [IsNormal X]
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsSeparated p] [QuasiCompact p]
    (z : Spec (.of Ω) ⟶ X)

local notation "π" => abelianFundamentalGroupHom

omit [IsNormal X] [Finite k] in
private theorem hasOpenCurve_of_test {A : Scheme.{u}} [IsIntegral A]
    (r : A ⟶ Spec (.of k)) [Smooth r] [QuasiCompact r] [IsSeparated r]
    (i : A ⟶ X) [Etale i] (hi : i ≫ p = r)
    {M : Type u} [Field M] [IsSepClosed M] (y : Spec (.of M) ⟶ A)
    (u : A ⟶ R) (h : HasOpenRelativeCurve r y u (π y i z)) : HasOpenCurve p z := by
  obtain ⟨Y, _, q, a, _, _, _, ha, _, L, _, _, t, ht⟩ := h
  have := LocallyQuasiFinite.of_comp a u
  have ha' : (a ≫ i) ≫ p = q := by rw [Category.assoc, hi, ha]
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  have := Smooth.isNormalIntegral_of_isIntegral q
  have := IsNormalIntegral.isNormal Y
  have hd : topologicalKrullDim Y = 1 := by
    simpa only [Nat.cast_one] using topologicalKrullDim_eq_of_smoothOfRelativeDimension q 1
  have : LocallyOfFiniteType ((a ≫ i) ≫ p) := by rw [ha']; infer_instance
  have := locallyOfFiniteType_of_comp (a ≫ i) p
  have : QuasiCompact ((a ≫ i) ≫ p) := by rw [ha']; infer_instance
  have := QuasiCompact.of_comp (a ≫ i) p
  obtain ⟨C, b, hb⟩ := exists_normalized_closure p (a ≫ i) hd
  refine ⟨C, L, inferInstance, inferInstance, t ≫ b, ?_⟩
  apply isOpen_abelian_range_of_comp (t ≫ b) t z b C.inclusion
  rw [hb, ← abelianFundamentalGroupHom_comp t a y i z]
  exact ht

/-- **Kerz–Schmidt 2.9(i)** over finite fields. Only the chosen
neighbourhood of a point of the proper family needs to be smooth. -/
theorem hasOpenCurve_of_proper_family (j : D ⟶ X) [Etale j]
    (d : R ⟶ Spec (.of k)) [IsCurve k d] [Smooth d] (f : D ⟶ R) [IsProper f]
    (hj : f ≫ d = j ≫ p) (hs : ∃ V : D.Opens, Nonempty V.toScheme ∧ Smooth (V.ι ≫ f)) :
    HasOpenCurve p z := by
  obtain ⟨V, _, _⟩ := hs
  obtain ⟨U, _, hu, _⟩ := Smooth.exists_isAffineOpen_isIntegral_nhd
    ((V.ι ≫ f) ≫ d) (Classical.arbitrary _)
  have : IsAffine U.toScheme := hu
  let i := U.ι ≫ V.ι
  have : IsOpenImmersion i := by unfold i; infer_instance
  have : Smooth (i ≫ f) := by unfold i; rw [Category.assoc]; infer_instance
  have : QuasiCompact i := QuasiCompact.of_comp i (f ≫ d)
  have : QuasiCompact (i ≫ j) := QuasiCompact.of_comp (i ≫ j) p
  have : Smooth (i ≫ f ≫ d) := by rw [← Category.assoc]; infer_instance
  let y := U.toScheme.algClosedPointHom (Classical.arbitrary U.toScheme)
  have : TotallyDisconnectedSpace (TopologicalAbelianization π₁ᵉᵗ(z)) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)
  have he : (i ≫ j) ≫ p = i ≫ f ≫ d := by rw [Category.assoc, hj]
  apply hasOpenCurve_of_test p z (i ≫ f ≫ d) (i ≫ j) he y (i ≫ f)
  have hv := verticalTarget_of_proper p d f z j hj.symm i y
  have h := relative_criterion (i ≫ f ≫ d) y (i ≫ f) _ hv d (Category.assoc _ _ _)
    ⟨⊤, inferInstance, inferInstance⟩
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := IsNormalIntegral.of_stalks X (IsNormal.stalk_normal (X := X))
  apply h.curve y
  rw [abelianFundamentalGroupHom_id]
  exact isOpen_abelian_range_etale y z (i ≫ j)

/-- **Kerz–Schmidt 2.9(iii)** over finite fields. The horizontal map
on relative tame quotients is the one induced by the finite normalization. -/
theorem exists_open_relative_horizontal (g : X ⟶ R)
    (d : R ⟶ Spec (.of k)) [IsCurve k d] [Smooth d]
    (hg : g ≫ d = p) (hs : ∃ V : X.Opens, Nonempty V.toScheme ∧ Smooth (V.ι ≫ g)) :
    ∃ C : ClosedCurve p, IsDominant (C.inclusion ≫ g) ∧
      ∃ (L : Type u) (_ : Field L) (_ : IsSepClosed L) (t : Spec (.of L) ⟶ C.normalized),
        IsOpen (Set.range (relativeAbelianMap C.base p C.inclusion (C.inclusion ≫ g) g
          t z C.inclusion_base rfl)) := by
  obtain ⟨V, _, _⟩ := hs
  have := (‹IsCurve k d›).toIsVariety.toIsIntegral
  have := isIntegral_of_isOpenImmersion V.ι
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := ⟨⟩
  let r := V.ι ≫ p
  let y := V.toScheme.algClosedPointHom (Classical.arbitrary V.toScheme)
  let F := toRelative p g z
  have ho : IsOpen (Set.range F) := by
    rw [show Set.range F = Set.univ from (surjective_toRelative p g z).range_eq]
    exact isOpen_univ
  have hv : (V.ι ≫ g) ≫ d = r := by rw [Category.assoc, hg]
  have : Smooth r := by rw [← hv]; infer_instance
  have hF := VerticalTarget.comp p z g F (verticalTarget_relative p g d hg z)
    r V.ι rfl y (V.ι ≫ g) (𝟙 _) (Category.comp_id _).symm
  obtain ⟨Y, _, q, a, _, _, _, ha, hq, L, _, _, t, ht⟩ :=
    openCurve_in_etale p z F r V.ι y (V.ι ≫ g) d hv ⟨⊤, inferInstance, inferInstance⟩ ho hF
  have := LocallyQuasiFinite.of_comp a (V.ι ≫ g)
  have ha' : (a ≫ V.ι) ≫ p = q := (Category.assoc _ _ _).trans ha
  obtain ⟨C, b, hb, ho'⟩ := exists_open_normalized_image p z F q (a ≫ V.ι) ha' t (by
    rw [← abelianFundamentalGroupHom_comp t a y V.ι z]
    exact ht)
  refine ⟨C, ?_, L, inferInstance, inferInstance, t ≫ b, ?_⟩
  · have : IsDominant (a ≫ V.ι ≫ g) :=
      (a ≫ V.ι ≫ g).isDominant_of_nonconstant_to_curve
        (IsCurve.topologicalKrullDim_eq_one (f := d)).le
        (not_subsingleton_range_of_curve q _)
    have : IsDominant (b ≫ C.inclusion ≫ g) := by
      rw [← Category.assoc, hb, Category.assoc]
      infer_instance
    exact IsDominant.of_comp b _
  · rw [range_relativeAbelianMap]
    exact ho'

end HigherDimensionalClassFieldTheory.Wiesend
