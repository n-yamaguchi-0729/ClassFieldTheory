/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TestCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.Reciprocity

/-! # Recovering the class group of an arithmetic or geometric curve -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable [IsIntegral X] (m : CurveModel X)

local notation "ι" => fromTest p m (𝟙 X)

private theorem fromSelf_cycles (a : ZeroCycle X) :
    ι (m.cycles a) = cycles p a := by
  have := p.arithmetic_jacobson
  rw [fromTest_cycles, ZeroCycle.push_id, AddMonoidHom.id_apply]

private theorem fromSelf_curve (C : ClosedCurve p) (a : C.model.Group) :
    ι (C.model.finitePush m C.inclusion a) = fromCurve p C a := by
  rw [← AddMonoidHom.comp_apply, ← fromTest_comp p m (𝟙 X) C.model C.inclusion]
  simp only [Category.comp_id, fromTest_inclusion]

/-- Construct the inverse on the whole presentation before invoking
the separation of the chosen curve group. -/
theorem exists_curveEquiv :
    ∃ e : Classes p ≃ₜ+ m.Group, (∀ a, e (cycles p a) = m.cycles a) ∧
      ∀ a, e.symm a = ι a := by
  have := m.jacobson
  let g (C : ClosedCurve p) := C.model.finitePush m C.inclusion
  have h (C : ClosedCurve p) (x : closedPoints C.normalized) :
      g C (branch p C x) = m.cycles (centre p C x) :=
    C.model.finitePush_cycles m C.inclusion _
  obtain ⟨φ, ⟨hφ, hd, hg⟩, _⟩ := existsUnique_lift p m.cycles g
    (fun C ↦ C.model.continuous_finitePush m C.inclusion) h
  have h₁ : (ι).comp φ = AddMonoidHom.id _ := by
    apply hom_ext p
    · intro d
      rw [AddMonoidHom.comp_apply, hd, fromSelf_cycles]
      rfl
    · intro C a
      rw [AddMonoidHom.comp_apply, hg]
      exact fromSelf_curve p m C a
  have h₂ : φ.comp ι = AddMonoidHom.id _ := by
    apply m.continuous_hom_ext (hφ.comp (continuous_fromTest _ _ _)) continuous_id
    intro a
    rw [AddMonoidHom.comp_apply, fromSelf_cycles, hd]
    rfl
  let e : Classes p ≃+ m.Group :=
    { φ with
      invFun := ι
      left_inv := fun a ↦ DFunLike.congr_fun h₁ a
      right_inv := fun a ↦ DFunLike.congr_fun h₂ a }
  exact ⟨⟨e, hφ, continuous_fromTest _ _ _⟩, hd, fun _ ↦ rfl⟩

/-- The mixed presentation in dimension one has the original full
curve topology, including all archimedean components in characteristic zero. -/
def curveEquiv : Classes p ≃ₜ+ m.Group := (exists_curveEquiv p m).choose

@[simp]
theorem curveEquiv_cycles (a : ZeroCycle X) : curveEquiv p m (cycles p a) = m.cycles a :=
  (exists_curveEquiv p m).choose_spec.1 a

theorem curveEquiv_symm (a : m.Group) : (curveEquiv p m).symm a = ι a :=
  (exists_curveEquiv p m).choose_spec.2 a

theorem curveEquiv_reciprocity {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ X) (a : Classes p) :
    m.reciprocity z (curveEquiv p m a) = reciprocity p z a := by
  have : T2Space (Additive (TopologicalAbelianization π₁ᵉᵗ(z))) :=
    (inferInstance : T2Space (TopologicalAbelianization π₁ᵉᵗ(z)))
  have he := (cycles_dense p).equalizer
    ((m.continuous_reciprocity z).comp (curveEquiv p m).continuous)
    (continuous_reciprocity p z)
  apply congr_fun (he ?_) a
  funext b
  change m.reciprocity z (curveEquiv p m (cycles p b)) = reciprocity p z (cycles p b)
  rw [curveEquiv_cycles, CurveModel.reciprocity_cycles p, reciprocity_cycles]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
