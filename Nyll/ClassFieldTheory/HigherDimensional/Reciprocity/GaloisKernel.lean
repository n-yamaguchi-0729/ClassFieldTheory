/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Basic
public import Nyll.EtaleFundamentalGroups.GeometricFiber.DeckNorm
public import Nyll.AlgebraicCurves.Models.ZeroCycles.IntrinsicPush
public import Nyll.SchemeTheory.Cycles.Zero.Support

/-! # Reciprocity kernels on Galois covers -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k K Ω Ω' : Type u} [Field k] [Finite k] [Field K] [Finite K]
    [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Spec (.of k)) [IsProper p] (x : Spec (.of Ω) ⟶ X)
    (q : Y ⟶ Spec (.of K)) [IsProper q] (y : Spec (.of Ω') ⟶ Y)

/-- Transfer a vanishing Artin class to a Galois cover. The resulting
cycle is supported over the original support downstairs. This assertion
does not use injectivity of reciprocity on either scheme. -/
theorem exists_artin_zero_push_eq_finrank_smul_of_isGalois
    (f : Y ⟶ X) [IsFiniteEtale f] (hf : IsGalois (mk f)) (b : ZeroCycle Y) :
    let := LocallyOfFiniteType.jacobsonSpace p
    artin p x (ZeroCycle.push f b) = 0 →
      ∃ c : ZeroCycle Y, artin q y c = 0 ∧
        ZeroCycle.push f c = f.finrank ((y ≫ f) (IsLocalRing.closedPoint Ω')) •
          ZeroCycle.push f b ∧
        ∀ w ∈ c.support, f.onClosedPoints w ∈ (ZeroCycle.push f b).support := by
  classical
  intro hX hb
  have := LocallyOfFiniteType.jacobsonSpace q
  obtain ⟨b', hb', hs⟩ := ZeroCycle.exists_push_eq_with_support f b
  have h : abelianFundamentalGroupHom y f x (artin q y b').toMul = 1 := by
    rw [artin_push q y p x, hb', hb]
    rfl
  have : ConnectedSpace (mk f).left := (inferInstance : ConnectedSpace Y)
  obtain ⟨σ, hσ⟩ := exists_deck_prod_eq_one (mk f) y x hf _ h
  let n := f.finrank ((y ≫ f) (IsLocalRing.closedPoint Ω'))
  let d (j : Fin n) : Y ⟶ Y := (σ j).asIso.hom.left
  have hd (j) : d j ≫ f = f := MorphismProperty.Over.w (σ j).asIso.hom
  have hft (j) : LocallyOfFiniteType (d j) :=
    .of_comp (g := f) (by rw [hd]; infer_instance)
  let t (j : Fin n) := ZeroCycle.push (d j) b'
  refine ⟨∑ j, t j, ?_, ?_, ?_⟩
  · apply Additive.toMul.injective
    rw [map_sum, toMul_sum]
    exact (Finset.prod_congr rfl fun j _ ↦ (artin_push q y q y (d j) b').symm).trans hσ
  · have ht (j) : ZeroCycle.push f (t j) = ZeroCycle.push f b := by
      dsimp only [t]
      rw [← AddMonoidHom.comp_apply, ← ZeroCycle.push_comp]
      simp only [hd, hb']
    rw [map_sum]
    simp only [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, n]
  · let P (w : closedPoints Y) := f.onClosedPoints w ∈ (ZeroCycle.push f b).support
    have ht (j) : (t j).filter P = t j := by
      dsimp only [t]
      rw [← ZeroCycle.push_filter (d j) P]
      apply congrArg (ZeroCycle.push (d j))
      apply (Finsupp.filter_eq_self_iff _ _).mpr
      intro w hw
      have he : f.onClosedPoints ((d j).onClosedPoints w) = f.onClosedPoints w := by
        apply Subtype.ext
        change (d j ≫ f) w.val = f w.val
        rw [hd]
      dsimp only [P]
      rw [he]
      exact hs w (Finsupp.mem_support_iff.mpr hw)
    have hr : (∑ j, t j).filter P = ∑ j, t j := by
      rw [Finsupp.filter_sum]
      exact Finset.sum_congr rfl fun j _ ↦ ht j
    exact fun w hw ↦ (Finsupp.filter_eq_self_iff _ _).mp hr w
      (Finsupp.mem_support_iff.mp hw)

/-- Suppose that reciprocity is injective on a finite étale Galois cover.
A cycle pushed from this cover and killed by reciprocity is then annihilated
in the Chow group by the number of sheets. -/
theorem nsmul_classOf_push_eq_zero_of_isGalois (f : Y ⟶ X) [IsFiniteEtale f]
    (hf : IsGalois (mk f)) (hi : Function.Injective (reciprocity q y)) (b : ZeroCycle Y) :
    let := LocallyOfFiniteType.jacobsonSpace p
    artin p x (ZeroCycle.push f b) = 0 →
      f.finrank ((y ≫ f) (IsLocalRing.closedPoint Ω')) •
        ChowZero.classOf p (ZeroCycle.push f b) = 0 := by
  intro hX hb
  obtain ⟨c, hc, he, _⟩ :=
    exists_artin_zero_push_eq_finrank_smul_of_isGalois p x q y f hf b hb
  have hz : ChowZero.classOf q c = 0 := hi (by rw [map_zero, reciprocity_classOf, hc])
  have h : ChowZero.classOf p (ZeroCycle.push f c) = 0 :=
    ChowZero.classOf_push_eq_zero q p f c hz
  rwa [he, map_nsmul] at h

end HigherDimensionalClassFieldTheory
