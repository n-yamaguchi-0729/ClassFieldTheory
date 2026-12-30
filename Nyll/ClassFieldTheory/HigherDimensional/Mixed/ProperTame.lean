/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TameChow
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ProperBoundary
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.KatoSaito

/-! # Proper arithmetic schemes and the tame comparison with Kato–Saito -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {X R : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [IsProper p]
    (g : X ⟶ R)

/-- Properness rules out finite boundary places on every normalization.
The infinite places still occur in the Chow comparison. -/
theorem relativeWild_eq_bot_of_proper : relativeWild p g = ⊥ := by
  apply bot_unique
  apply (relativeWild_le_iff p g _).mpr
  intro C
  suffices C.model.principal (C.inclusion ≫ g) = ⊥ by rw [this]; exact bot_le
  generalize C.model = m
  cases m with
  | vertical v c =>
    exact bot_unique (((CurveModel.vertical v c).principal_le_boundary _).trans
      (vertical_boundary_eq_bot v c (C.inclusion ≫ p)).le)
  | horizontal K j =>
    have hj := surjective_numberRing_of_proper K j (C.inclusion ≫ p)
    change (Arithmetic.relativeUnits K j _).toAddSubgroup = ⊥
    rw [Arithmetic.relativeUnits_eq_bot K j _ hj, map_bot]

/-- Topological inverse to the projection by a subgroup proved trivial. -/
def trivialQuotient {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    (H : AddSubgroup A) (h : H = ⊥) : A ≃ₜ+ (A ⧸ H) := by
  let e := AddEquiv.ofBijective (QuotientAddGroup.mk' H)
    ⟨(AddMonoidHom.ker_eq_bot_iff _).mp ((QuotientAddGroup.ker_mk' H).trans h),
      QuotientAddGroup.mk'_surjective _⟩
  refine ⟨e, QuotientAddGroup.continuous_mk,
    (QuotientAddGroup.isQuotientMap_mk H).continuous_iff.mpr ?_⟩
  exact continuous_id.congr fun a => (e.symm_apply_apply a).symm

/-- There is no loss of information on passing to tame classes. -/
def properRelativeEquiv : Classes p ≃ₜ+ RelativeClasses p g :=
  trivialQuotient _ (relativeWild_eq_bot_of_proper p g)

@[simp]
theorem properRelativeEquiv_apply (a : Classes p) :
    properRelativeEquiv p g a = relativeQuotient p g a := rfl

variable [IsIntegral X] {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)

local notation "B" => Additive (TopologicalAbelianization π₁ᵉᵗ(z))

theorem wildMonodromy_eq_bot_of_proper : wildMonodromy p g z = ⊥ := by
  rw [wildMonodromy_eq, relativeWild_eq_bot_of_proper, AddSubgroup.map_bot]
  have : T2Space B := inferInstanceAs (T2Space (TopologicalAbelianization π₁ᵉᵗ(z)))
  exact bot_unique (AddSubgroup.topologicalClosure_minimal _ le_rfl isClosed_singleton)

/-- In particular, wild monodromy does not kill complex conjugation. -/
def properRelativeAbelianEquiv : B ≃ₜ+ RelativeAbelian p g z :=
  trivialQuotient _ (wildMonodromy_eq_bot_of_proper p g z)

@[simp]
theorem properRelativeEquiv_reciprocity (a : Classes p) :
    relativeReciprocity p g z (properRelativeEquiv p g a) =
      properRelativeAbelianEquiv p g z (reciprocity p z a) := rfl

local notation "q" => QuotientAddGroup.mk' (realInertia z)

/-- The projection from tame classes to ordinary cycles corresponds
to requiring real splitting. This already holds for singular X. -/
theorem chowReciprocity_relativeToChow (a : RelativeClasses p g) :
    chowReciprocity p z (relativeToChow p g a) =
      q ((properRelativeAbelianEquiv p g z).symm (relativeReciprocity p g z a)) := by
  obtain ⟨x, rfl⟩ := (properRelativeEquiv p g).surjective a
  rw [properRelativeEquiv_reciprocity, ContinuousAddEquiv.symm_apply_apply]
  exact chowReciprocity_toChowZero p z x

theorem arithmeticChowEquiv_symm_relative [IsDominant p] (hX : IsRegular X)
    (a : RelativeClasses p g) :
    (arithmeticChowEquiv p hX z).symm
      (q ((properRelativeAbelianEquiv p g z).symm (relativeReciprocity p g z a))) =
        relativeToChow p g a :=
  (arithmeticChowEquiv p hX z).symm_apply_eq.mpr (chowReciprocity_relativeToChow p g z a).symm

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
