/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.FiniteEtaleComponent

/-! # A finite étale cover adapted to a smooth family of curves -/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {W Y V B C : Scheme.{u}}

/-- A clopen part of a finite étale cover after finite étale base change
is itself finite étale over the original family on the restricted base. -/
theorem exists_finiteEtale_map_of_clopen_pullback
    (r : Y ⟶ W) (e : V ⟶ Y) [IsFinite e] [Etale e] (A : W.Opens)
    (b : B ⟶ A.toScheme) [IsFinite b] [Etale b]
    (i : C ⟶ pullback (e ≫ r) (b ≫ A.ι)) [IsOpenImmersion i] [IsClosedImmersion i] :
    ∃ c : C ⟶ (r ⁻¹ᵁ A).toScheme, IsFinite c ∧ Etale c ∧
      c ≫ (r ∣_ A) = i ≫ pullback.snd (e ≫ r) (b ≫ A.ι) ≫ b ∧
      c ≫ (r ⁻¹ᵁ A).ι = i ≫ pullback.fst (e ≫ r) (b ≫ A.ι) ≫ e := by
  let t := b ≫ A.ι
  let R := (isPullback_morphismRestrict r A).flip
  let Q := IsPullback.of_hasPullback r t
  let u := R.lift (pullback.fst r t) (pullback.snd r t ≫ b)
    (by rw [pullback.condition, Category.assoc])
  let v := Q.lift (pullback.fst (e ≫ r) t ≫ e) (pullback.snd (e ≫ r) t)
    (by rw [Category.assoc, pullback.condition])
  have hu : IsPullback u (pullback.snd r t) (r ∣_ A) b :=
    (IsPullback.of_hasPullback r (b ≫ A.ι)).of_right' R
  have hv : IsPullback (pullback.fst (e ≫ r) t) v e (pullback.fst r t) :=
    (IsPullback.of_hasPullback (e ≫ r) t).of_bot' Q
  have : IsFinite u := MorphismProperty.of_isPullback (P := @IsFinite) hu.flip inferInstance
  have : Etale u := MorphismProperty.of_isPullback (P := @Etale) hu.flip inferInstance
  have : IsFinite v := MorphismProperty.of_isPullback (P := @IsFinite) hv inferInstance
  have : Etale v := MorphismProperty.of_isPullback (P := @Etale) hv inferInstance
  refine ⟨i ≫ v ≫ u, inferInstance, inferInstance, ?_, ?_⟩
  · rw [Category.assoc, Category.assoc, hu.w, ← Category.assoc v,
      show v ≫ pullback.snd r t = _ from Q.lift_snd _ _ _]
  · rw [Category.assoc, Category.assoc,
      show u ≫ (r ⁻¹ᵁ A).ι = _ from R.lift_fst _ _ _, ← hv.w]

/-- After shrinking a smooth integral family over a smooth integral base, a
nonempty finite étale cover is dominated on a component by a family with
geometrically integral fibres over a finite étale cover of the base.
The map back to the restricted total space is finite étale and surjective. -/
theorem exists_finiteEtale_curve_component
    {k : Type u} [Field k] [IsIntegral W] [IsIntegral Y] [Nonempty V]
    (p : W ⟶ Spec (.of k)) [Smooth p] (r : Y ⟶ W) [Smooth r] [QuasiCompact r]
    (e : V ⟶ Y) [IsFinite e] [Etale e] :
    ∃ A : W.Opens, (A : Set W).Nonempty ∧ IsAffineOpen A ∧
      ∃ (B : Scheme.{u}) (b : B ⟶ A.toScheme) (C : Scheme.{u})
        (c : C ⟶ (r ⁻¹ᵁ A).toScheme) (d : C ⟶ B) (l : C ⟶ V),
        IsIntegral B ∧ IsFinite b ∧ Etale b ∧ Surjective b ∧
        IsIntegral C ∧ IsFinite c ∧ Etale c ∧ Surjective c ∧
        GeometricallyIntegral d ∧ c ≫ (r ∣_ A) = d ≫ b ∧ c ≫ (r ⁻¹ᵁ A).ι = l ≫ e := by
  obtain ⟨A, hA, ha, B, b, hB, hfb, heb, hsb, C, i, hi, hi', hC, hg, -⟩ :=
    exists_finiteEtale_geometricallyIntegral_component p (e ≫ r)
  obtain ⟨c, hfc, hec, hc, hl⟩ := exists_finiteEtale_map_of_clopen_pullback r e A b i
  have : Nonempty (r ⁻¹ᵁ A).toScheme := ⟨c (Classical.arbitrary C)⟩
  have : IsIntegral (r ⁻¹ᵁ A).toScheme := isIntegral_of_isOpenImmersion (r ⁻¹ᵁ A).ι
  have hsc : Surjective c :=
    ⟨Set.range_eq_univ.mp <| IsClopen.eq_univ
      ⟨c.isClosedMap.isClosed_range, c.isOpenMap.isOpen_range⟩ (Set.range_nonempty _)⟩
  exact ⟨A, hA, ha, B, b, C, c, i ≫ pullback.snd _ _, i ≫ pullback.fst _ _,
    hB, hfb, heb, hsb, hC, hfc, hec, hsc, hg, hc.trans (Category.assoc _ _ _).symm,
    hl.trans (Category.assoc _ _ _).symm⟩

end AlgebraicGeometry
