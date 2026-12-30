/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataArithmetic
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataGeometricAssembly
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataRelativeTame
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveTameness

/-! # Kerz–Schmidt 5.1. Realization of abelian covering data

The relative tameness condition is imposed after an étale change of
the source. Both choices of base curve are permitted. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

local notation "ξ₀" F:max => Spec.algebraMap F (SeparableClosure F)

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable {p} {D : SplittingRule X} {Y T : Scheme.{u}}
    {L Ω : Type u} [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]

/-- Tameness over a curve in §3. On a vertical base one tests the
missing places with centre on the curve. On an arithmetic base one
tests all vertical places and precisely the horizontal places with centre. -/
inductive TameOverCurve (D : SplittingRule X) : Prop where
  /-- A smooth family over a smooth curve in positive characteristic. -/
  | vertical {Y R : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ X) [Etale i]
      {k : Type u} [Field k] [Finite k] (d : R ⟶ Spec (.of k)) [IsCurve k d] [Smooth d]
      (g : Y ⟶ R) [Smooth g] [QuasiCompact g] [IsSeparated g]
      (ht : TameDatumOver (g ≫ d) g (D.pull i)) : TameOverCurve D
  /-- A smooth family over an open number ring. -/
  | horizontal {Y R : Scheme.{u}} [IsIntegral Y] [IsIntegral R] (i : Y ⟶ X) [Etale i]
      (b : R ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType b] [QuasiCompact b] [IsSeparated b]
      (hr : HasNumberModel R) (g : Y ⟶ R) [Smooth g] [QuasiCompact g] [IsSeparated g]
      (ht : ∀ C : ClosedCurve (g ≫ b), ∀ N : OpenNormalSubgroup π₁ᵉᵗ(C.model.generic),
        (D.pull (C.inclusion ≫ i)).Fits N →
          C.model.TameStabilizer (C.inclusion ≫ g) N.toSubgroup) : TameOverCurve D

attribute [local instance] IsVariety.toIsIntegral

variable [IsIntegral X]

theorem AbelianDatum.realizable_of_tame_fibration (h : AbelianDatum p D)
    {k : Type u} [Field k] [Finite k] {R : Scheme.{u}}
    (d : R ⟶ Spec (.of k)) [IsCurve k d] [Smooth d]
    (g : X ⟶ R) [Smooth g] [QuasiCompact g] [IsSeparated g]
    (ht : TameDatumOver (g ≫ d) g D) : D.Realizable := by
  have := LocallyOfFiniteType.jacobsonSpace d
  have hℓ := CharP.prime_ringChar k
  have H := h.primary hℓ
  apply h.realizable_of_characteristic (g ≫ d)
  let t := specULiftZIsTerminal.from (Spec (.of k))
  have : IsFinite t := isFinite_fieldPoint (𝟙 _) t
  have H' : AbelianDatum (g ≫ d ≫ t) (D.primary (ringChar k)) := by
    simpa only [SplittingRule.pull_id] using H.pull (g ≫ d ≫ t) (𝟙 X)
  apply H'.realizable_over_smooth_base t d (.inr (smoothOfRelativeDimension_one_of_isCurve k d))
    hℓ g (SplittingRule.HasPoints.isPrimary h.points hℓ)
  exact .inr (H.unramified_of_normalizations (g ≫ d) g
    (h.unramified_vertical (g ≫ d) g d rfl ht))

omit [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] [IsIntegral X] in
theorem TameOverCurve.cases_of_not_dominant (ht : TameOverCurve D)
    (hn : ¬ IsDominant p) :
    ∃ (Y R : Scheme.{u}) (_ : IsIntegral Y) (i : Y ⟶ X) (_ : Etale i)
      (k : Type u) (_ : Field k) (_ : Finite k) (d : R ⟶ Spec (.of k)) (_ : IsCurve k d)
      (_ : Smooth d) (g : Y ⟶ R) (_ : Smooth g) (_ : QuasiCompact g) (_ : IsSeparated g),
        TameDatumOver (g ≫ d) g (D.pull i) := by
  cases ht with
  | vertical i d g he =>
    exact ⟨_, _, inferInstance, i, inferInstance, _, inferInstance, inferInstance, d,
      inferInstance, inferInstance, g, inferInstance, inferInstance, inferInstance, he⟩
  | @horizontal Y R _ _ i _ b _ _ _ hr g _ _ _ ht =>
    exfalso
    obtain ⟨K, _, _, j, _⟩ := hr
    have : IsDominant b := dominant_of_nonclosed_integer_image b (genericPoint R)
      (by
        rw [specULiftZIsTerminal.hom_ext b (specULiftZIsTerminal.from R)]
        exact horizontal_base K j)
    have : IsDominant g := ⟨g.isOpenMap.isOpen_range.dense (Set.range_nonempty g)⟩
    have : IsDominant (i ≫ p) := by
      rw [specULiftZIsTerminal.hom_ext (i ≫ p) (g ≫ b)]; infer_instance
    exact hn (IsDominant.of_comp i p)

/-- **Kerz–Schmidt 5.1**, base point free form. -/
theorem AbelianDatum.realizable (h : AbelianDatum p D) (hX : IsRegular X)
    (ht : Flat p ∨ TameOverCurve D) : D.Realizable := by
  by_cases hd : IsDominant p
  · exact h.realizable_of_dominant hX
  obtain ⟨Y, R, _, i, _, k, _, _, d, _, _, g, _, _, _, he⟩ :=
    (ht.resolve_left fun _ => hd p.arithmetic_dominant).cases_of_not_dominant hd
  let t := specULiftZIsTerminal.from (Spec (.of k))
  have : IsFinite t := isFinite_fieldPoint (𝟙 _) t
  exact h.toIsCoveringDatum.of_realizable_pull hX i
    ((h.pull (g ≫ d ≫ t) i).realizable_of_tame_fibration d g he)

omit [IsIntegral X] in
/-- **Kerz–Schmidt 5.1**. Unique realization, with no boundedness
assumption on the point indices or the curve quotients. -/
theorem CoveringData.abelian_realization [ConnectedSpace X] (A : CoveringData p)
    (ha : A.IsAbelian) (hX : IsRegular X) (ht : Flat p ∨ TameOverCurve A.points.rule)
    (z : Spec (.of Ω) ⟶ X) :
    letI := integral_of_connected_regular hX
    ∃! N : OpenNormalSubgroup π₁ᵉᵗ(z), A.Realizes N ∧
      IsMulCommutative (π₁ᵉᵗ(z) ⧸ N.toSubgroup) := by
  have := integral_of_connected_regular hX
  have := isNormal_of_isRegular X hX
  exact A.existsUnique_abelian ha z ((A.isAbelian_iff.mp ha).realizable hX ht)

omit [IsIntegral X] in
/-- Proposition 3.6 for arbitrary abelian data, with no boundedness condition. -/
theorem CoveringData.abelian_trivialization [ConnectedSpace X] (A : CoveringData p)
    (ha : A.IsAbelian) (hX : IsRegular X) (ht : Flat p ∨ TameOverCurve A.points.rule) :
    ∃ (Y : Scheme.{u}) (i : Y ⟶ X), IsIntegral Y ∧ Etale i ∧
      (A.points.rule.pull i).Trivial := by
  have := integral_of_connected_regular hX
  have := isNormal_of_isRegular X hX
  let z := X.algClosedPointHom (Classical.arbitrary X)
  obtain ⟨N, ⟨hn, -⟩, -⟩ := A.abelian_realization ha hX ht z
  exact (A.existsUnique_iff_etale z hX).mp ⟨N, hn, fun M hm => A.unique M N hm hn⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
