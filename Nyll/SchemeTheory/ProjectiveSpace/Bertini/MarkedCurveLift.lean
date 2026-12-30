/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.FiniteFieldLift
public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.MarkedSection
public import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension

/-! # Lifting a finite set of points of a surface to a single smooth curve -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

local notation "ξ" F:max E:max => Spec.map (CommRingCat.ofHom (algebraMap F E))

variable {k : Type u} [Field k] [Finite k] (p : X ⟶ Spec (.of k))

omit [Finite k] in
private theorem range_finiteFieldPoint_subset_closedPoints [LocallyOfFiniteType p]
    {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X) :
    Set.range x ⊆ closedPoints X := by
  let : Algebra k F := (Spec.preimage (x ≫ p)).hom.toAlgebra
  have hx : ξ k F = x ≫ p := Spec.map_preimage _
  have : IsFinite (x ≫ p) := by
    rw [← hx]
    exact (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr .of_finite)
  have : LocallyOfFiniteType x := locallyOfFiniteType_of_comp x p
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  rintro _ ⟨z, rfl⟩
  exact x.closedPoints_subset_preimage_closedPoints
    (show z ∈ closedPoints (Spec (.of F)) from isClosed_singleton)

/-- On a smooth geometrically integral projective surface over a finite
field, one smooth projective curve lifts every finite-field-valued point
supported in a given finite set. All lifts use the same degree, coprime
to any prescribed positive integer. -/
theorem exists_smooth_projective_curve_lifting [Smooth p] [IsProper p]
    [GeometricallyIntegral p] (hp : IsProjectiveMorphism p)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    {S : Set X} (hS : S.Finite) (m : ℕ) (hm : 0 < m) :
    ∃ n : ℕ, 0 < n ∧ Nat.Coprime n m ∧
      ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K)
        (C : Scheme.{u}) (q : C ⟶ Spec (.of K)) (i : C ⟶ X),
        Module.finrank k K = n ∧ IsCurve K q ∧ IsProper q ∧ SmoothOfRelativeDimension 1 q ∧
        GeometricallyIntegral q ∧ IsProjectiveMorphism q ∧ IsFinite i ∧
        i ≫ p = q ≫ ξ k K ∧ i.LiftsFiniteFieldPoints S n := by
  obtain ⟨K, fld, fin, alg, cop, C, j, hj, sm, gi, pr, he, hr, -⟩ :=
    exists_smooth_section_coprime_through (d := 0) p hp hd
      (hS.inter_of_left (closedPoints X)) (fun _ h ↦ h.2) m hm
  let t := ξ k K
  let r := pullback.fst p t
  let q := j ≫ pullback.snd p t
  have : Module.Finite k K := .of_finite
  have : IsFinite t := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : IsIntegral C := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : IsProper q := isProper_of_isProjectiveMorphism q pr
  have hdim : topologicalKrullDim C = 1 := by simpa only [zero_add, Nat.cast_one] using he
  have hc : IsCurve K q :=
    { toIsVariety := { toIsIntegral := inferInstance }, topologicalKrullDim_eq_one := hdim }
  have hq := smoothOfRelativeDimension_one_of_isCurve K q
  refine ⟨Module.finrank k K, Module.finrank_pos, cop, K, fld, fin, alg, C, q, j ≫ r,
    rfl, hc, inferInstance, hq, gi, pr, inferInstance, ?_, ?_⟩
  · change (j ≫ pullback.fst p t) ≫ p = (j ≫ pullback.snd p t) ≫ t
    rw [Category.assoc, pullback.condition, Category.assoc]
  · intro F _ _ x hx
    apply exists_liftSpec_of_range_subset K p j x
    intro z hz
    exact hr z ⟨hx hz, range_finiteFieldPoint_subset_closedPoints p x hz⟩

end AlgebraicGeometry
