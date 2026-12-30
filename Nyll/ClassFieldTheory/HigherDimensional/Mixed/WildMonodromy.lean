/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveTameness
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.RelativeClasses
public import Nyll.ProCGroups.Abelian.ClosedTests

/-! # The tame abelian fundamental group over an arithmetic curve -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {X R : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (g : X ⟶ R) (z : Spec (.of Ω) ⟶ X)

local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "B" => Additive G
local notation "ρ" => reciprocity p z

/-- Reciprocity on every class of the normalized curve, including
the local factors at missing places. -/
theorem reciprocity_fromCurve (C : ClosedCurve p)
    {L : Type u} [Field L] [IsSepClosed L] (y : Spec (.of L) ⟶ C.normalized)
    (a : C.model.Group) :
    abelianFundamentalGroupHom y C.inclusion z (C.model.reciprocity y a).toMul =
      (ρ (fromCurve p C a)).toMul := by
  let θ := abelianFundamentalGroupHom y C.inclusion z
  have : T2Space B := inferInstanceAs (T2Space G)
  have he : θ.toMonoidHom.toAdditive.comp (C.model.reciprocity y) =
      (ρ).comp (fromCurve p C) := by
    apply C.model.continuous_hom_ext (θ.continuous.comp (C.model.continuous_reciprocity y))
      ((continuous_reciprocity p z).comp (continuous_fromCurve p C))
    intro d
    have := p.arithmetic_jacobson
    rw [AddMonoidHom.comp_apply, C.model.reciprocity_cycles C.base,
      AddMonoidHom.comp_apply, fromCurve_cycles, reciprocity_cycles]
    exact congrArg Additive.ofMul (artin_push C.base y p z C.inclusion d)
  exact congrArg Additive.toMul (DFunLike.congr_fun he a)

/-- The action on a finite abelian quotient of the fundamental group is
tame if its pullback on each normalized curve is tame. -/
def TameQuotient (H : AddSubgroup B) : Prop :=
  ∀ C : ClosedCurve p, C.model.TameStabilizer (C.inclusion ≫ g)
    ((H.toSubgroup'.comap
      (abelianFundamentalGroupHom C.model.generic C.inclusion z).toMonoidHom).comap
        (TopologicalAbelianization.mk _))

/-- Intersection of the kernels of the tame finite abelian quotients.
Its definition uses only the actions on the curve fibres. -/
def wildMonodromy : AddSubgroup B :=
  ⨅ H : OpenAddSubgroup B, ⨅ _ : TameQuotient p g z H.toAddSubgroup, H.toAddSubgroup

/-- The maximal relative tame abelian quotient with the profinite topology. -/
abbrev RelativeAbelian := B ⧸ wildMonodromy p g z

theorem tameQuotient_iff (H : AddSubgroup B) (ho : IsOpen (H : Set B)) :
    TameQuotient p g z H ↔ (relativeWild p g).map ρ ≤ H := by
  rw [AddSubgroup.map_le_iff_le_comap, relativeWild_le_iff, TameQuotient]
  apply forall_congr'
  intro C
  let y := C.model.generic
  let θ := abelianFundamentalGroupHom y C.inclusion z
  let J := H.toSubgroup'.comap θ.toMonoidHom
  have hj : IsOpen (J : Set (TopologicalAbelianization π₁ᵉᵗ(y))) :=
    IsOpen.preimage θ.continuous ho
  rw [C.model.tameStabilizer_iff _ J hj]
  have he : J.toAddSubgroup.comap (C.model.reciprocity y) =
      (H.comap ρ).comap (fromCurve p C) := by
    ext a
    exact (congrArg (· ∈ H.toSubgroup') (reciprocity_fromCurve p z C y a)).to_iff
  rw [he]

theorem wildMonodromy_eq :
    wildMonodromy p g z = ((relativeWild p g).map ρ).topologicalClosure := by
  have : TotallyDisconnectedSpace G :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)
  have : TotallyDisconnectedSpace B := inferInstanceAs (TotallyDisconnectedSpace G)
  have := nonarchimedean_of_totallyDisconnected B
  apply le_antisymm
  · apply le_closed_of_open_tests _ _ (AddSubgroup.isClosed_topologicalClosure _)
    intro H ho hh
    have ht := (tameQuotient_iff p g z H ho).mpr
      ((AddSubgroup.le_topologicalClosure _).trans hh)
    exact iInf₂_le_of_le (⟨H, ho⟩ : OpenAddSubgroup B) ht le_rfl
  · refine le_iInf₂ fun H ht => AddSubgroup.topologicalClosure_minimal _ ?_ H.isClosed
    exact (tameQuotient_iff p g z H.toAddSubgroup H.isOpen).mp ht

theorem isClosed_wildMonodromy : IsClosed (wildMonodromy p g z : Set B) := by
  rw [wildMonodromy_eq]
  exact AddSubgroup.isClosed_topologicalClosure _

theorem wildMonodromy_le_iff (H : AddSubgroup B) (ho : IsOpen (H : Set B)) :
    wildMonodromy p g z ≤ H ↔ TameQuotient p g z H := by
  rw [wildMonodromy_eq, tameQuotient_iff p g z H ho]
  exact ⟨fun h => (AddSubgroup.le_topologicalClosure _).trans h,
    fun h => AddSubgroup.topologicalClosure_minimal _ h (H.isClosed_of_isOpen ho)⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
