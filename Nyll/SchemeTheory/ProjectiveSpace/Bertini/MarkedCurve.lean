/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.FiniteFieldLift
public import Nyll.SchemeTheory.Morphisms.ProjectiveConstants
public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.MarkedSection
public import Nyll.SchemeTheory.LocalGeometry.FiniteDimension
import Nyll.SchemeTheory.Cycles.Zero.FiniteFieldClass
import Nyll.SchemeTheory.FiniteEtale.Basic
import Mathlib.RingTheory.Etale.Field
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension

/-! # A curve lifting finitely many points, with a uniform degree constraint

The ground field need not be algebraically closed in the function field.
The same extension degree works at every marked point, including points
presented over larger finite fields.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

local notation "ι" F:max E:max => Spec.map (CommRingCat.ofHom (algebraMap F E))

variable {X Y C : Scheme.{u}}

/-- The degrees of uniform lifts multiply under composition. -/
theorem Scheme.Hom.LiftsFiniteFieldPoints.comp {i : C ⟶ Y} {j : Y ⟶ X}
    {S : Set X} {a b : ℕ} (hj : j.LiftsFiniteFieldPoints S a)
    (hi : i.LiftsFiniteFieldPoints (j ⁻¹' S) b) :
    (i ≫ j).LiftsFiniteFieldPoints S (a * b) := by
  intro F _ _ x hx
  obtain ⟨E, _, _, _, y, hy, ha⟩ := hj x hx
  have hs : Set.range y ⊆ j ⁻¹' S := by
    rintro _ ⟨z, rfl⟩
    change j (y z) ∈ S
    rw [← Scheme.Hom.comp_apply, hy, Scheme.Hom.comp_apply]
    exact hx (Set.mem_range_self _)
  obtain ⟨L, _, _, _, w, hw, hb⟩ := hi y hs
  let : Algebra F L := Algebra.compHom L (algebraMap F E)
  have : IsScalarTower F E L := .of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite F E := .of_finite
  have : Module.Finite E L := .of_finite
  refine ⟨L, inferInstance, inferInstance, inferInstance, w, ?_, ?_⟩
  · rw [← Category.assoc, hw, Category.assoc, hy, ← Category.assoc, ← Spec.map_comp]
    rfl
  · rw [← Module.finrank_mul_finrank F E L, ha, hb]

private theorem finiteFieldEtale (F E : Type u) [Field F] [Finite F] [Field E]
    [Finite E] [Algebra F E] : IsFiniteEtale (ι F E) := by
  have : Module.Finite F E := .of_finite
  rw [IsFiniteEtale.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.finiteEtale_algebraMap_iff]
  exact ⟨⟨Algebra.FormallyEtale.of_isSeparable F E,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩, inferInstance⟩

/-- A smooth projective integral scheme of positive dimension over a finite
field admits a finite map from a smooth proper integral curve lifting any
prescribed finite set after extensions of one degree prime to `m`. -/
theorem exists_finite_smooth_curve_lifting
    {k : Type u} [Field k] [Finite k] [IsIntegral X] (p : X ⟶ Spec (.of k))
    [Smooth p] (hp : IsProjectiveMorphism p) (hd : 0 < topologicalKrullDim X)
    {S : Set X} (hS : S.Finite) (m : ℕ) (hm : 0 < m) :
    ∃ (n : ℕ) (C : Scheme.{u}) (i : C ⟶ X), 0 < n ∧ Nat.Coprime n m ∧
      IsIntegral C ∧ topologicalKrullDim C = 1 ∧ IsFinite i ∧
      SmoothOfRelativeDimension 1 (i ≫ p) ∧ i.LiftsFiniteFieldPoints S n := by
  obtain ⟨d, he⟩ := exists_nat_topologicalKrullDim p
  cases d with
  | zero => simp only [he, CharP.cast_eq_zero, lt_self_iff_false] at hd
  | succ d =>
    clear hd
    induction d generalizing k X with
    | zero =>
      have := isProper_of_isProjectiveMorphism p hp
      rw [Nat.cast_one] at he
      have : IsCurve k p := { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := he }
      refine ⟨1, X, 𝟙 X, Nat.one_pos, Nat.coprime_one_left _, inferInstance, he,
        inferInstance, ?_, ?_⟩
      · rw [Category.id_comp]
        exact smoothOfRelativeDimension_one_of_isCurve k p
      · intro F _ _ x _
        refine ⟨F, inferInstance, inferInstance, inferInstance, x, ?_, Module.finrank_self F⟩
        rw [Category.comp_id, show ι F F = 𝟙 _ from Spec.map_id _,
          Category.id_comp]
    | succ d ih =>
      obtain ⟨L, _, _, _, q, hq, _, hpr, _⟩ := hp.exists_geometricallyIntegral_constants
      have : Finite L := Module.finite_of_finite k
      have := isProper_of_isProjectiveMorphism q hpr
      obtain ⟨K, _, _, _, hK, Y, j, _, _, _, hj, he', hr, -⟩ :=
        exists_smooth_section_coprime_through q hpr he
          (hS.inter_of_left (closedPoints X)) (fun _ h ↦ h.2) m hm
      let t := pullback.snd q (ι L K)
      let r := pullback.fst q (ι L K)
      let f := j ≫ r
      have := finiteFieldEtale L K
      have := finiteFieldEtale k L
      have : Module.Finite L K := .of_finite
      have : IsIntegral Y := GeometricallyIntegral.isIntegral_of_subsingleton (j ≫ t)
      have hf : f.LiftsFiniteFieldPoints S (Module.finrank L K) := by
        intro E _ _ x hx
        have := ChowZero.isFinite_fieldPoint q x
        have := LocallyOfFiniteType.jacobsonSpace q
        apply exists_liftSpec_of_range_subset K q j x
        intro z hz
        apply hr z
        refine ⟨hx hz, ?_⟩
        obtain ⟨v, hv⟩ := hz
        rw [← hv]
        exact x.closedPoints_subset_preimage_closedPoints
          (show v ∈ closedPoints (Spec (.of E)) from isClosed_singleton)
      obtain ⟨n, C, i, hn, hc, hC, hd, hi, hs, h⟩ :=
        ih (j ≫ t) hj (f.finite_preimage hS) he'
      refine ⟨_, C, i ≫ f, Nat.mul_pos Module.finrank_pos hn, hK.mul_left hc, hC, hd,
        inferInstance, ?_, hf.comp h⟩
      have hft : f ≫ q = (j ≫ t) ≫ ι L K := by
        unfold f r t
        rw [Category.assoc, pullback.condition, Category.assoc]
      rw [Category.assoc, ← hq, ← Category.assoc f, hft, ← Category.assoc,
        ← Category.assoc]
      have : SmoothOfRelativeDimension 1 ((i ≫ j ≫ t) ≫ ι L K) :=
        smoothOfRelativeDimension_comp 1 0 _ _
      exact smoothOfRelativeDimension_comp 1 0 _ _

end AlgebraicGeometry
