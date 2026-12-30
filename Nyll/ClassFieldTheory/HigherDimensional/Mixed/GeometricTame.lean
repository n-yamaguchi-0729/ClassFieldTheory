/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ConstantWild
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.GeometricPush
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.RelativeSequence
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameReciprocity
public import Nyll.ProCGroups.Abelian.QuotientTransport

/-! # Arithmetic and geometric tame classes on a vertical scheme -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

variable {k : Type u} [Field k] [Finite k]

/-- Comparison of the wild subgroups on one curve, including extension
of the finite field of constants. -/
theorem CurveModel.geometricEquiv_mem_principal_iff {T : Scheme.{u}} [IsIntegral T]
    (m : CurveModel T) (c : T ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (p : T ⟶ Spec (.of (ULift.{u} ℤ))) (x : CurveClasses c) :
    m.geometricEquiv c x ∈ m.principal p ↔ x ∈ curveWild c := by
  let b := specULiftZIsTerminal.from (Spec (.of k))
  have : IsFinite b := isFinite_fieldPoint (𝟙 _) b
  have hb : b (genericPoint _) = specULiftZIsTerminal.from T (genericPoint T) := by
    rw [specULiftZIsTerminal.hom_ext (specULiftZIsTerminal.from T) (c ≫ b),
      Scheme.Hom.comp_apply]
    exact congrArg b (Subsingleton.elim _ _)
  cases m with
  | horizontal K j =>
    exfalso
    apply horizontal_base K j
    rw [← hb]
    have := Scheme.Hom.arithmetic_jacobson (𝟙 (Spec (.of (ULift.{u} ℤ))))
    exact b.closedPoints_subset_preimage_closedPoints (isClosed_discrete _)
  | vertical v d =>
    obtain ⟨i, _, _⟩ := vertical_structure_of_generic b v (hb.trans (vertical_base v d _))
    have he : c ≫ i = d :=
      (cancel_mono (primeMap v)).mp (specULiftZIsTerminal.hom_ext _ _)
    let n := CurveModel.vertical v d
    exact constantEquiv_mem_curveWild c d i he (n.geometricEquiv c) (n.geometricEquiv_cycles c) x

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (c : X ⟶ Spec (.of k)) [LocallyOfFiniteType c] [QuasiCompact c] [IsSeparated c]

local notation "ι" => geometricIndex p c
local notation "E" => geometricEquiv p c

theorem summandEquiv_mem_wild (C : ClosedCurve p) (x : C.model.Group) :
    summandEquiv p c C x ∈ curveWild (ι C).base ↔ x ∈ C.model.principal (C.inclusion ≫ p) := by
  let m : CurveModel (ι C).normalized := C.model
  have h := m.geometricEquiv_mem_principal_iff (ι C).base (C.inclusion ≫ p)
    ((m.geometricEquiv (ι C).base).symm x)
  erw [(m.geometricEquiv (ι C).base).apply_symm_apply x] at h
  exact h.symm

theorem geometricEquiv_wild :
    (relativeWild p p).map (E).toAddEquiv.toAddMonoidHom = wildSubgroup c := by
  apply le_antisymm
  · rw [AddSubgroup.map_le_iff_le_comap, relativeWild_le_iff]
    intro C x hx
    change E (fromCurve p C x) ∈ wildSubgroup c
    rw [geometricEquiv_fromCurve]
    exact curveWild_le_comap c (ι C) ((summandEquiv_mem_wild p c C x).mpr hx)
  · apply (wildSubgroup_le_iff c _).mpr
    intro C
    obtain ⟨D, rfl⟩ := (ι).surjective C
    intro x hx
    obtain ⟨a, rfl⟩ := (summandEquiv p c D).surjective x
    exact ⟨fromCurve p D a,
      fromCurve_mem_relativeWild p p D ((summandEquiv_mem_wild p c D a).mp hx),
      geometricEquiv_fromCurve p c D a⟩

/-- Vertical comparison on the full tame group, with inverse and topology. -/
def geometricTameEquiv : TameClasses p ≃ₜ+ Wiesend.TameClasses c :=
  quotientTransport E _ _ (fun a => by
    rw [← geometricEquiv_wild p c]
    exact AddSubgroup.mem_map_iff_mem (E).injective)

@[simp]
theorem geometricTameEquiv_mk (a : Classes p) :
    geometricTameEquiv p c (relativeQuotient p p a) = tameQuotient c (E a) := rfl

variable [IsIntegral X] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)

/-- The two definitions of the tame abelian kernel agree inside the
same actual fundamental group. -/
theorem vertical_wildMonodromy :
    wildMonodromy p p z = Wiesend.wildMonodromy c z := by
  have he : (Wiesend.reciprocity c z).comp (E).toAddEquiv.toAddMonoidHom = reciprocity p z :=
    AddMonoidHom.ext (geometricEquiv_reciprocity p c z)
  rw [wildMonodromy_eq, Wiesend.wildMonodromy_eq, ← geometricEquiv_wild p c,
    AddSubgroup.map_map, he]

/-- Quotient comparison induced by the identity of the étale group. -/
def geometricTameAbelianEquiv : RelativeAbelian p p z ≃ₜ+ Additive (TameAbelian c z) :=
  quotientTransport (ContinuousAddEquiv.refl _) (wildMonodromy p p z)
    (Wiesend.wildMonodromy c z) (fun a => by rw [vertical_wildMonodromy p c z]; rfl)

theorem geometricTameEquiv_reciprocity (a : TameClasses p) :
    geometricTameAbelianEquiv p c z (relativeReciprocity p p z a) =
      tameReciprocity c z (geometricTameEquiv p c a) := by
  obtain ⟨b, rfl⟩ := surjective_relativeQuotient p p a
  rw [relativeReciprocity_mk, geometricTameEquiv_mk, tameReciprocity_mk,
    geometricEquiv_reciprocity]
  rfl

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
