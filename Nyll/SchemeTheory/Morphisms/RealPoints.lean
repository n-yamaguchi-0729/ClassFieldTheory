/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Field.ULift

/-! # Complete splitting at real points of a scheme -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open scoped ComplexConjugate

namespace AlgebraicGeometry

/-- Complex conjugation on the source of a geometric point. -/
def complexConjugation :
    Spec (.of (ULift.{u} ℂ)) ⟶ Spec (.of (ULift.{u} ℂ)) :=
  Spec.map (CommRingCat.ofHom
    (ULift.ringEquiv.symm.toRingHom.comp ((starRingEnd ℂ).comp ULift.ringEquiv.toRingHom)))

/-- The map of spectra induced by the inclusion of the real numbers. -/
def complexification :
    Spec (.of (ULift.{u} ℂ)) ⟶ Spec (.of (ULift.{u} ℝ)) :=
  Spec.map (CommRingCat.ofHom
    (ULift.ringEquiv.symm.toRingHom.comp (Complex.ofRealHom.comp ULift.ringEquiv.toRingHom)))

variable {X Y Z : Scheme.{u}}

/-- A complex point fixed by conjugation. -/
def IsRealPoint (x : Spec (.of (ULift.{u} ℂ)) ⟶ X) : Prop := complexConjugation ≫ x = x

theorem IsRealPoint.comp {x : Spec (.of (ULift.{u} ℂ)) ⟶ X} (h : IsRealPoint x) (f : X ⟶ Y) :
    IsRealPoint (x ≫ f) := by rw [IsRealPoint, ← Category.assoc, h]

theorem isRealPoint_comp_iff (x : Spec (.of (ULift.{u} ℂ)) ⟶ X) (f : X ⟶ Y) [Mono f] :
    IsRealPoint (x ≫ f) ↔ IsRealPoint x := by
  rw [IsRealPoint, IsRealPoint, ← Category.assoc, cancel_mono]

theorem isRealPoint_complexification : IsRealPoint complexification.{u} := by
  rw [IsRealPoint, complexConjugation, complexification, ← Spec.map_comp]
  apply congrArg Spec.map
  ext r
  exact Complex.conj_ofReal r.down

/-- A complex point of an affine scheme is specified by an ordinary,
possibly noninjective, homomorphism of rings to the complex numbers. -/
def complexPoint {A : Type u} [CommRing A] (φ : A →+* ℂ) :
    Spec (.of (ULift.{u} ℂ)) ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp φ))

theorem complexPoint_comp {A B : Type u} [CommRing A] [CommRing B]
    (φ : B →+* ℂ) (g : A →+* B) :
    complexPoint φ ≫ Spec.map (CommRingCat.ofHom g) = complexPoint (φ.comp g) := by
  rw [complexPoint, ← Spec.map_comp]
  rfl

theorem complexPoint_surjective (A : Type u) [CommRing A] :
    Function.Surjective (complexPoint (A := A)) := by
  intro p
  obtain ⟨φ, rfl⟩ := Spec.homEquiv.symm.surjective p
  exact ⟨(ULift.ringEquiv : ULift.{u} ℂ ≃+* ℂ).toRingHom.comp φ.hom, rfl⟩

theorem isRealPoint_complexPoint_iff {A : Type u} [CommRing A] (φ : A →+* ℂ) :
    IsRealPoint (complexPoint φ) ↔ ∀ a, conj (φ a) = φ a := by
  rw [IsRealPoint, complexPoint, complexConjugation, ← Spec.map_comp, Spec.map_injective.eq_iff]
  exact ⟨fun h a => congrArg ULift.down (ConcreteCategory.congr_hom h a),
    fun h => CommRingCat.hom_ext (RingHom.ext fun a => ULift.ext (h a))⟩

/-- Descent of complex points by passing to their residue fields.
No finiteness, smoothness or separatedness hypothesis is needed. -/
theorem isRealPoint_iff (p : Spec (.of (ULift.{u} ℂ)) ⟶ X) :
    IsRealPoint p ↔ ∃ x : Spec (.of (ULift.{u} ℝ)) ⟶ X, complexification ≫ x = p := by
  refine ⟨?_, by rintro ⟨x, rfl⟩; exact isRealPoint_complexification.comp x⟩
  obtain ⟨⟨x, φ⟩, rfl⟩ := (Scheme.SpecToEquivOfField _ _).symm.surjective p
  let f := ULift.ringEquiv.toRingHom.comp φ.hom
  change IsRealPoint (complexPoint f ≫ X.fromSpecResidueField x) → _
  rw [isRealPoint_comp_iff, isRealPoint_complexPoint_iff]
  intro h
  have he (a) : ((f a).re : ℂ) = f a := Complex.conj_eq_iff_re.mp (h a)
  let g : X.residueField x →+* ℝ :=
    { toFun := fun a => (f a).re
      map_zero' := by simp only [map_zero, Complex.zero_re]
      map_one' := by simp only [map_one, Complex.one_re]
      map_add' := fun a b => by simp only [map_add, Complex.add_re]
      map_mul' := fun a b => by
        apply Complex.ofReal_injective
        rw [he, Complex.ofReal_mul, he, he, map_mul] }
  refine ⟨Spec.map (CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp g)) ≫
    X.fromSpecResidueField x, ?_⟩
  change complexification ≫ _ ≫ _ = Spec.map φ ≫ _
  rw [← Category.assoc, complexification, ← Spec.map_comp]
  congr 2
  ext a
  exact he a

theorem complexification_injective :
    Function.Injective (fun x : Spec (.of (ULift.{u} ℝ)) ⟶ X => complexification ≫ x) := by
  intro x y
  obtain ⟨⟨a, φ⟩, rfl⟩ := (Scheme.SpecToEquivOfField _ _).symm.surjective x
  obtain ⟨⟨b, ψ⟩, rfl⟩ := (Scheme.SpecToEquivOfField _ _).symm.surjective y
  let t : Spec (.of (ULift.{u} ℂ)) := ⟨⊥, inferInstance⟩
  change complexification ≫ Spec.map φ ≫ _ = complexification ≫ Spec.map ψ ≫ _ → _
  intro h
  have hab : a = b := by
    simpa only [Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply] using
      congrArg (fun f : Spec (.of (ULift.{u} ℂ)) ⟶ X => f t) h
  subst b
  rw [← Category.assoc, ← Category.assoc, cancel_mono, complexification,
    ← Spec.map_comp, ← Spec.map_comp, Spec.map_injective.eq_iff] at h
  have he : φ = ψ := by
    ext r
    exact Complex.ofReal_injective (congrArg ULift.down (ConcreteCategory.congr_hom h r))
  subst ψ
  rfl

/-- For a finite étale morphism, complete splitting over all real
points means that every geometric point of each such fibre is real. -/
def SplitsAtRealPoints (f : Y ⟶ X) : Prop :=
  ∀ y : Spec (.of (ULift.{u} ℂ)) ⟶ Y, IsRealPoint (y ≫ f) → IsRealPoint y

theorem splitsAtRealPoints_iff (f : Y ⟶ X) :
    SplitsAtRealPoints f ↔
      ∀ (x : Spec (.of (ULift.{u} ℝ)) ⟶ X) (y : Spec (.of (ULift.{u} ℂ)) ⟶ Y),
        y ≫ f = complexification ≫ x →
          ∃ z : Spec (.of (ULift.{u} ℝ)) ⟶ Y, z ≫ f = x ∧ complexification ≫ z = y := by
  constructor
  · intro h x y he
    obtain ⟨z, hz⟩ := (isRealPoint_iff y).mp (h y (by
      rw [he]
      exact isRealPoint_complexification.comp x))
    exact ⟨z, complexification_injective (by
      change complexification ≫ z ≫ f = complexification ≫ x
      rw [← Category.assoc, hz, he]), hz⟩
  · intro h y hy
    obtain ⟨x, hx⟩ := (isRealPoint_iff _).mp hy
    obtain ⟨z, _, hz⟩ := h x y hx.symm
    exact (isRealPoint_iff y).mpr ⟨z, hz⟩

end AlgebraicGeometry
