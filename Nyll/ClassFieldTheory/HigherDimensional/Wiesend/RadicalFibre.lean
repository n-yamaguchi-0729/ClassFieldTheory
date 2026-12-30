/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.VerticalFibre
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RadicalCurve
public import Nyll.EtaleFundamentalGroups.Inertia.BoundaryRadical
public import Nyll.SchemeTheory.Morphisms.EtaleSquare
import Nyll.SchemeTheory.Morphisms.SmoothCurveCompletion

/-! # Killing ordinary fibre units after extracting boundary roots -/

public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

open EtaleFundamentalGroups.Inertia

variable {k E : Type u} [Field k] [Finite k] [Field E]
    {X S A Y D C : Scheme.{u}} (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (θ : Classes (j ≫ f ≫ r) →+ T) (hθ : Continuous θ)
    {n : ℕ} (hn : IsUnit (n : k)) (hpow : ∀ a, n • θ a = 0)

include ht hθ hn hpow in
/-- The restriction of a bounded character to a curve étale over the
open fibre is unramified once the boundary equations acquire roots. -/
theorem unramified_on_rooted_fibre (w : Spec (.of E) ⟶ S) [IsIntegral D]
    (q : D ⟶ Spec (.of E)) [SmoothOfRelativeDimension 1 q]
    (b : D ⟶ X) [IsProper (b ≫ f ≫ r)] [SmoothOfRelativeDimension 1 (b ≫ f ≫ r)]
    (sq : IsPullback b q f w)
    (a : Y ⟶ A) [IsFinite a] (o : Y ⟶ D) [IsOpenImmersion o] (so : IsPullback a o j b)
    [IsCurve k (a ≫ j ≫ f ≫ r)] [SmoothOfRelativeDimension 1 (a ≫ j ≫ f ≫ r)]
    (c : C ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (t : C ⟶ A) [LocallyOfFiniteType t] (hc : t ≫ j ≫ f ≫ r = c)
    (i : C ⟶ Y) [Etale i] (hi : i ≫ a = t) (hr : BoundaryRoots f j (t ≫ j) n) :
    curveUnits c ≤ (restrictCurve (j ≫ f ≫ r) θ c t hc).ker := by
  have : IsIntegral C := inferInstance
  have he : i ≫ a ≫ j ≫ f ≫ r = c := by rw [← Category.assoc, hi, hc]
  obtain ⟨Z, d, l, _, _, _, _, hl, ext⟩ := exists_smooth_curve_completion c
  obtain ⟨g, hg, hgl⟩ := ext (b ≫ f ≫ r) (i ≫ o)
    (by rw [Category.assoc, ← Category.assoc o, ← so.w, Category.assoc, he])
  have : IsProper (g ≫ b ≫ f ≫ r) := by rw [hg]; infer_instance
  have : IsProper g := IsProper.of_comp g (b ≫ f ≫ r)
  have hroot : BoundaryRoots f j (l ≫ g ≫ b) n := by
    rw [← Category.assoc, hgl, Category.assoc, ← so.w, ← Category.assoc, hi]
    exact hr
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h => hn.ne_zero (by rw [h, Nat.cast_zero])
  have hmap := restrictCurve_curvePush (j ≫ f ≫ r) θ hθ c (a ≫ j ≫ f ≫ r) i he a rfl
  subst t
  rw [← hmap]
  apply curveUnits_le_ker_of_parameter_roots c d l hl _ (b ≫ f ≫ r) o i he g hgl ht _
    (continuous_restrictCurve _ _ hθ _ _ _) hn
  · intro x
    exact hpow _
  intro x hx
  rw [preimage_range_of_isPullback j so] at hx
  exact parameter_root_of_boundary_roots f j q b sq d g l hn0 hroot x hx

variable [GeometricallyConnected f] {B V Z : Scheme.{u}}
    (b : B ⟶ S) (r' : B ⟶ Spec (.of k)) [Smooth r'] [IsSeparated r'] [QuasiCompact r']
    (g : Z ⟶ B) [IsProper g] [SmoothOfRelativeDimension 1 g] [GeometricallyConnected g]
    (l : V ⟶ Z) [IsOpenImmersion l] [QuasiCompact l]
    (e : V ⟶ A) [LocallyOfFiniteType e] (he : e ≫ j ≫ f ≫ r = l ≫ g ≫ r')

include ht hθ hn hpow in
/-- The roots on the new chart kill the entire vertical unit obstruction,
even though the covers of individual fibres need not be Galois. -/
theorem verticalUnits_of_boundary_roots
    (et : EtaleSquare e (l ≫ g) (j ≫ f) b) (hr : BoundaryRoots f j (e ≫ j) n) :
    VerticalUnits (l ≫ g ≫ r')
      (θ.comp (mapClasses (l ≫ g ≫ r') (j ≫ f ≫ r) e he)) (l ≫ g) := by
  apply verticalUnits_of_fibres r' g l _ (hθ.comp (continuous_mapClasses _ _ _ _))
  intro F _ _ w D C q i sq a _ o _ so _ _
  have : IsIntegral C := inferInstance
  have hs := so.paste_vert sq
  have hw : (a ≫ e) ≫ j ≫ f = (o ≫ q) ≫ w ≫ b := by
    rw [Category.assoc, et.w, ← Category.assoc a, hs.w, Category.assoc]
  obtain ⟨Y, U, d, m, v, u, t, _, _, sy, _, _, _, _, _, _, su, _, _, ht', hu⟩ :=
    exists_open_curve_fibre r f j (w ≫ b) (a ≫ e) (o ≫ q) hw
  have : Etale t := et.etale_map hs (su.paste_vert sy) t ht' hu
  have hr' : BoundaryRoots f j ((a ≫ e) ≫ j) n := by
    rw [Category.assoc]
    exact hr.precomp a
  rw [restrictCurve_comp (j ≫ f ≫ r) θ hθ]
  exact unramified_on_rooted_fibre r f j ht θ hθ hn hpow (w ≫ b)
    d m sy v u su _ _ _ t ht' hr'

end HigherDimensionalClassFieldTheory.Wiesend
