/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.GenericPreimage
public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.MarkedOpen

/-! # Marking a point and meeting a prescribed open in an étale chart -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {k E : Type u} [Field k] [Finite k] [Field E]
    {P A : Scheme.{u}} [IsIntegral P] (p : P ⟶ Spec (.of k)) [Smooth p]
    (hp : IsProjectiveMorphism p) (hd : 0 < topologicalKrullDim P)

include hp hd in
/-- Pull a marked curve back to the chart. Every nonempty open of the
pullback meets the prescribed open, including on the component through
the marked point. -/
theorem exists_curve_etale_chart_meeting [IsIntegral A] [IsAffine A] (g : A ⟶ P)
    [Etale g] (U : A.Opens) (hU : (U : Set A).Nonempty) (x : Spec (.of E) ⟶ A)
    (m : ℕ) (hm : 0 < m) :
    ∃ (n : ℕ) (B : Scheme.{u}) (i : B ⟶ A), 0 < n ∧ Nat.Coprime n m ∧
      IsFinite i ∧ SmoothOfRelativeDimension 1 (i ≫ g ≫ p) ∧
      i.LiftsFiniteFieldPoints (Set.range x) n ∧ Dense (i ⁻¹' U) := by
  have := isProper_of_isProjectiveMorphism p hp
  have : CompactSpace P := QuasiCompact.compactSpace_of_compactSpace p
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsNoetherian P := ⟨⟩
  have := LocallyOfFiniteType.isLocallyNoetherian (g ≫ p)
  have : IsNoetherian A := ⟨⟩
  obtain ⟨V, hv, hpre⟩ := g.exists_generic_open_preimage_le U hU
  have := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨v, hv', hc⟩ := nonempty_inter_closedPoints
    (show (V : Set P).Nonempty from ⟨_, hv⟩) V.isOpen.isLocallyClosed
  have : Finite (P.residueField v) := p.finite_residueField_of_closed ⟨v, hc⟩
  let a : Spec (.of (P.residueField v)) ⟶ P := P.fromSpecResidueField v
  obtain ⟨n, C, i, hn, hcop, _, _, _, hs, hl⟩ := exists_finite_smooth_curve_lifting p hp hd
    (((Set.finite_range x).image g).union (Set.finite_range a)) m hm
  obtain ⟨F, _, _, _, y, hy, _⟩ := hl a Set.subset_union_right
  have hne : (i ⁻¹' V).Nonempty := by
    refine ⟨y default, ?_⟩
    change i (y default) ∈ V
    rw [← Scheme.Hom.comp_apply, hy, Scheme.Hom.comp_apply]
    have ha (b : Spec (.of (P.residueField v))) : a b = v := P.fromSpecResidueField_apply v b
    rw [ha]
    exact hv'
  refine ⟨n, _, pullback.snd i g, hn, hcop, inferInstance, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← pullback.condition, Category.assoc]
    exact smoothOfRelativeDimension_comp 0 1 (pullback.fst i g) (i ≫ p)
  · intro F _ _ w hw
    exact hl.pullback_snd g w (hw.trans (fun _ ht ↦ Or.inl (Set.mem_image_of_mem g ht)))
  · apply Dense.mono _ (((V.isOpen.preimage i.continuous).dense hne).preimage
      (pullback.fst i g).isOpenMap)
    intro b hb
    apply hpre
    change g (pullback.snd i g b) ∈ V
    rw [← Scheme.Hom.comp_apply, ← pullback.condition]
    exact hb

end AlgebraicGeometry
