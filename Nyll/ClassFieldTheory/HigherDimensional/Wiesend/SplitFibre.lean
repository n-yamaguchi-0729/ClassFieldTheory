/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.SplitCurveUnits
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenFibre
import Nyll.SchemeTheory.Descent.SmoothTwist

/-! # Removing tame ramification on a single fibre by multiplication -/

public section

universe u v

open CategoryTheory AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k E : Type u} [Field k] [Finite k] [Field E] [Finite E]
    {X S A : Scheme.{u}} (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    {T : Type v} [AddCommGroup T] (θ : Classes (j ≫ f ≫ r) →+ T)

private theorem nsmul_units {Y V : Scheme.{u}} [IsIntegral Y]
    (d : Y ⟶ Spec (.of k)) [IsProper d] [SmoothOfRelativeDimension 1 d]
    (l : V ⟶ Y) [IsOpenImmersion l]
    (q : Y ⟶ Spec (.of E)) (h : HasSplitBoundary q l)
    (c : V ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c] (hc : l ≫ d = c)
    {a : CurveClasses c} (ha : a ∈ curveUnits c) :
    (Nat.card E - 1) • a ∈ curveWild c := by
  subst c
  exact nsmul_curveUnits_of_split d l q h ha

/-- For a tame character, the order of the multiplicative group of
the fibre field clears every boundary residue when the boundary splits. -/
theorem fibreUnits_nsmul_of_split (h : HasSplitBoundary f j)
    (hw : wildSubgroup (j ≫ f ≫ r) ≤ θ.ker) (w : Spec (.of E) ⟶ S) :
    FibreUnits r f j ((Nat.card E - 1) • θ) w := by
  intro Y V q i sq a _ l _ sl _ _ x hx
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := Smooth.geometricallyIntegral_of_geometricallyConnected f
  have : GeometricallyIntegral q :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) sq inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : SmoothOfRelativeDimension 1 q :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) sq inferInstance
  have : IsProper q := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  have : IsProper (q ≫ w ≫ r) := by
    have := ZeroCycle.isFinite_fieldPoint (𝟙 (Spec (.of k))) (w ≫ r)
    infer_instance
  have : SmoothOfRelativeDimension 1 (q ≫ w ≫ r) := by
    let : Algebra k E := (Spec.preimage (w ≫ r)).hom.toAlgebra
    rw [← show Spec.algebraMap k E = w ≫ r from Spec.map_preimage _]
    have := SemilinearDescent.etale_constants k E
    exact smoothOfRelativeDimension_comp 1 0 _ _
  have hl : l ≫ q ≫ w ≫ r = a ≫ j ≫ f ≫ r := by
    rw [← Category.assoc q, ← sq.w, Category.assoc, ← Category.assoc, ← sl.w, Category.assoc]
  have h₁ := nsmul_units (q ≫ w ≫ r) l q (h.change sq sl) _ hl hx
  let ψ := restrictCurve (j ≫ f ≫ r) θ (a ≫ j ≫ f ≫ r) a rfl
  have he : ψ ((Nat.card E - 1) • x) = 0 :=
    hw (wildSubgroup_le_comap_mapClasses _ _ a rfl (curveEquiv_symm_mem_wild _ h₁))
  rw [map_nsmul] at he
  exact he

end HigherDimensionalClassFieldTheory.Wiesend
