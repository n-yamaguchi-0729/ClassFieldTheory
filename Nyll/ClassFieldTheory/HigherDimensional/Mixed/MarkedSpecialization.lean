/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.IncidentCurve
public import Nyll.EtaleFundamentalGroups.Arithmetic.DeckPoint
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.Normal

/-! # Algebraic lifts of regular horizontal specializations -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

variable {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

/-- The given point of the scheme lies on a rational branch of the
closure of the specified generic point. -/
def HasBranch (x : closedPoints X) (a : X) : Prop :=
  ∃ (C : ClosedCurve p) (b : Spec (X.residueField x.val) ⟶ C.normalized),
    b ≫ C.inclusion = X.fromSpecResidueField x.val ∧ C.inclusion (genericPoint _) = a

/-- Section-ring coordinates of the point on the base of the cover. -/
def specialization {Ω : Type u} [Field Ω] (W : FiniteEtale X) [IsAffine W.left]
    (φ : Γ(W.left, ⊤) →+* Ω) : X :=
  (Spec.map (CommRingCat.ofHom φ) ≫ W.left.isoSpec.inv ≫ W.hom) (genericPoint _)

/-- The generic point cut out by a local horizontal DVR quotient has
an algebraic lift to any connected cover. Equations in the kernel of
the DVR quotient specialize to zero on the lift. -/
theorem exists_marked_specialization (Ω : Type u) [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    (W : FiniteEtale X) [IsConnected W] [IsAffine W.left]
    (x : closedPoints X) {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CharZero A] (f : X.presheaf.stalk x.val →+* A) (hf : Function.Surjective f) :
    ∃ φ : Γ(W.left, ⊤) →+* Ω, HasBranch p x (specialization W φ) ∧
      ∀ r : Γ(X, ⊤), f (X.presheaf.germ ⊤ x.val trivial r) = 0 → φ (W.hom.appTop r) = 0 := by
  let j := Spec.map (CommRingCat.ofHom f)
  let i := j ≫ X.fromSpecStalk x.val
  have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ hf
  have : IsNormal (Spec (.of A)) :=
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed A)
  obtain ⟨C, k, hk, he⟩ := exists_incident_of_immediate p i x
    (immediateSpecialization_of_dvr_immersion j)
  have hn : ¬ IsClosed ({C.base (genericPoint _)} : Set (Spec (.of (ULift.{u} ℤ)))) := by
    intro hc
    obtain ⟨K, _, _, d, _⟩ := C.base.exists_vertical_structure hc
    obtain ⟨a, _⟩ := Spec.homEquiv.symm.surjective (k ≫ d)
    have : CharZero K := (a.hom : K →+* A).charZero
    exact not_finite K
  obtain ⟨K, _, _, b, _⟩ := C.base.exists_horizontal_open C.dimension_normalized.le hn
  let a : K →ₐ[ℚ] Ω := IsAlgClosed.lift
  let u := Spec.map (CommRingCat.ofHom a.toRingHom)
  let v := u ≫ Arithmetic.genericSource K b ≫ C.inclusion
  have hv : v (genericPoint _) = C.inclusion (genericPoint _) := by
    have hu : u (genericPoint _) = genericPoint _ := Subsingleton.elim _ _
    rw [Scheme.Hom.comp_apply, hu, Scheme.Hom.comp_apply, genericPoint_eq_of_isDominant]
  let w := fiberObjEquivHom v W (Classical.arbitrary _)
  obtain ⟨φ, hφ : Spec.map φ = _⟩ := Spec.homEquiv.symm.surjective (w.left ≫ W.left.isoSpec.hom)
  have hv' : Spec.map φ ≫ W.left.isoSpec.inv ≫ W.hom = v := by
    rw [hφ, Category.assoc, Iso.hom_inv_id_assoc]
    exact w.w
  refine ⟨φ.hom, ⟨C, ?_⟩, fun r hr ↦ ?_⟩
  · have := IsLocalHom.of_surjective f hf
    have hx : i (IsLocalRing.closedPoint A) = x.val := by
      have hj : j (IsLocalRing.closedPoint A) = IsLocalRing.closedPoint _ :=
        IsLocalRing.comap_closedPoint f
      exact (congrArg (X.fromSpecStalk x.val) hj).trans Scheme.fromSpecStalk_closedPoint
    obtain ⟨z, hz⟩ := exists_residue_lift i _ hx
    exact ⟨z ≫ k, by rw [Category.assoc, hk, hz], by
      change _ = (Spec.map φ ≫ W.left.isoSpec.inv ≫ W.hom) _
      rw [hv', hv]⟩
  · have hφ' : Spec.map φ = w.left ≫ W.left.toSpecΓ := hφ
    have h₁ : Spec.map (W.hom.appTop ≫ φ) = v ≫ X.toSpecΓ := by
      rw [Spec.map_comp, hφ', Category.assoc, ← Scheme.toSpecΓ_naturality, ← Category.assoc]
      exact congrArg (· ≫ X.toSpecΓ) (show w.left ≫ W.hom = v from w.w)
    have h₂ : Spec.map (X.presheaf.germ ⊤ x.val trivial ≫ CommRingCat.ofHom f) =
        i ≫ X.toSpecΓ := by
      erw [Spec.map_comp, Category.assoc, Scheme.fromSpecStalk_toSpecΓ]
      rfl
    have hh : Spec.map (W.hom.appTop ≫ φ) (genericPoint _) =
        Spec.map (X.presheaf.germ ⊤ x.val trivial ≫ CommRingCat.ofHom f) (genericPoint _) := by
      rw [h₁, h₂, Scheme.Hom.comp_apply v, Scheme.Hom.comp_apply i, hv, he]
    rw [genericPoint_eq_bot_of_affine, genericPoint_eq_bot_of_affine] at hh
    change r ∈ (Spec.map (W.hom.appTop ≫ φ) (⊥ : PrimeSpectrum Ω)).asIdeal
    rw [hh]
    exact hr

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
