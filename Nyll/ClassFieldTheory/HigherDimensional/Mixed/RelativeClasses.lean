/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurvePrincipal
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.Pushforward

/-! # Kerz–Schmidt §7, the tame group relative to an arithmetic curve -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X R : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (g : X ⟶ R)

/-- Use the normalized closed curves and their individual places. -/
def relativeWild : AddSubgroup (Classes p) :=
  ⨆ C : ClosedCurve p, (C.model.principal (C.inclusion ≫ g)).map (fromCurve p C)

theorem relativeWild_le_iff (H : AddSubgroup (Classes p)) :
    relativeWild p g ≤ H ↔ ∀ C : ClosedCurve p,
      C.model.principal (C.inclusion ≫ g) ≤ H.comap (fromCurve p C) := by
  simp only [relativeWild, iSup_le_iff, AddSubgroup.map_le_iff_le_comap]

theorem fromCurve_mem_relativeWild (C : ClosedCurve p) {a : C.model.Group}
    (ha : a ∈ C.model.principal (C.inclusion ≫ g)) :
    fromCurve p C a ∈ relativeWild p g :=
  (relativeWild_le_iff p g _).mp le_rfl C ha

/-- Arbitrary finite test curves give the same relations, even with
ramification and on a singular ambient scheme. -/
theorem fromTest_mem_relativeWild (hR : HasNumberModel R) {T : Scheme.{u}} [IsIntegral T]
    (m : CurveModel T) (i : T ⟶ X) [IsFinite i]
    {a : m.Group} (ha : a ∈ m.principal (i ≫ g)) :
    fromTest p m i a ∈ relativeWild p g := by
  obtain ⟨C, f, _, hf, he⟩ := fromTest_eq_comp p m i
  have := C.model.jacobson
  have := surjective_of_finite_curves f m.dimension C.model.dimension
  rw [he, AddMonoidHom.comp_apply]
  apply fromCurve_mem_relativeWild
  rw [← hf, Category.assoc] at ha
  exact m.principal_le_comap_push C.model f hR (C.inclusion ≫ g) ha

/-- Tame classes with the quotient topology. -/
abbrev RelativeClasses := Classes p ⧸ relativeWild p g

/-- Projection modulo the relative principal units. -/
def relativeQuotient : Classes p →+ RelativeClasses p g :=
  QuotientAddGroup.mk' (relativeWild p g)

theorem continuous_relativeQuotient : Continuous (relativeQuotient p g) :=
  QuotientAddGroup.continuous_mk

theorem surjective_relativeQuotient : Function.Surjective (relativeQuotient p g) :=
  QuotientAddGroup.mk'_surjective _

theorem relativeQuotient_ker : (relativeQuotient p g).ker = relativeWild p g :=
  QuotientAddGroup.ker_mk' _

/-- The absolute case uses the terminal integer scheme. -/
abbrev TameClasses := RelativeClasses p p

local notation "D" => AddSubgroup.connectedComponentOfZero (Classes p)

/-- Openness at the absolute tame level, retaining the contribution
of signs at the real places. -/
theorem isOpen_wild_sup_component :
    IsOpen ((relativeWild p p ⊔ D : AddSubgroup (Classes p)) : Set (Classes p)) := by
  apply (isOpen_subgroup_iff p _).mpr
  intro C
  apply AddSubgroup.isOpen_mono (H₂ := (relativeWild p p ⊔ D).comap (fromCurve p C))
    _ (C.model.isOpen_principal_sup_component (C.inclusion ≫ p))
  apply sup_le
  · exact ((relativeWild_le_iff p p _).mp le_rfl C).trans (AddSubgroup.comap_mono le_sup_left)
  · intro a ha
    have h := (continuous_fromCurve p C).mapsTo_connectedComponent 0 ha
    rw [map_zero] at h
    exact (le_sup_right : D ≤ relativeWild p p ⊔ D) h

variable {Y : Scheme.{u}} (q : Y ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (f : X ⟶ Y) [IsFinite f] (h : Y ⟶ R) (hR : HasNumberModel R)

include hR in
theorem relativeWild_le_comap_push :
    relativeWild p (f ≫ h) ≤ (relativeWild q h).comap (push p q f) := by
  apply (relativeWild_le_iff p (f ≫ h) _).mpr
  intro C a ha
  change push p q f (fromCurve p C a) ∈ relativeWild q h
  rw [push_fromCurve]
  exact fromTest_mem_relativeWild q h hR C.model (C.inclusion ≫ f) (by rwa [Category.assoc])

/-- The relative norm uses the original finite pushforward. -/
def relativePush (hR : HasNumberModel R) :
    RelativeClasses p (f ≫ h) →+ RelativeClasses q h :=
  QuotientAddGroup.map _ _ (push p q f) (relativeWild_le_comap_push p q f h hR)

@[simp]
theorem relativePush_mk (a : Classes p) :
    relativePush p q f h hR (relativeQuotient p (f ≫ h) a) =
      relativeQuotient q h (push p q f a) := rfl

theorem continuous_relativePush : Continuous (relativePush p q f h hR) :=
  continuous_coinduced_dom.2 ((continuous_relativeQuotient q h).comp (continuous_push p q f))

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
