/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.Artin
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.Density
import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # Reciprocity with horizontal and vertical contributions -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]
    (z : Spec (.of Ω) ⟶ X)

local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "B" => Additive Π

theorem CurveModel.reciprocity_cycles (m : CurveModel X) (a : ZeroCycle X) :
    m.reciprocity z (m.cycles a) = artin p z a := by
  have he : (m.reciprocity z).comp m.cycles = artin p z := by
    apply ZeroCycle.hom_ext
    intro x
    have := p.arithmetic_finite_residueField x
    rw [AddMonoidHom.comp_apply, m.reciprocity_point, artin_point]
  exact DFunLike.congr_fun he a

variable [QuasiCompact p] [IsSeparated p]

/-- The two kinds of Artin maps agree on the identified branches. -/
theorem exists_curve_map (C : ClosedCurve p) :
    ∃ g : C.model.Group →+ B, Continuous g ∧ ∀ x, g (branch p C x) = artin p z (centre p C x) := by
  let η := C.normalized.genericExtensionMorphism (SeparableClosure C.normalized.functionField)
  let θ := abelianFundamentalGroupHom η C.inclusion z
  refine ⟨θ.toMonoidHom.toAdditive.comp (C.model.reciprocity η),
    θ.continuous.comp (C.model.continuous_reciprocity η), ?_⟩
  intro x
  have := p.arithmetic_jacobson
  rw [AddMonoidHom.comp_apply, branch, CurveModel.reciprocity_cycles C.base]
  exact congrArg Additive.ofMul (artin_push C.base η p z C.inclusion (ZeroCycle.point x))

theorem exists_reciprocity :
    ∃ ρ : Classes p →+ B, Continuous ρ ∧ ∀ d, ρ (cycles p d) = artin p z d := by
  choose g hc he using exists_curve_map p z
  obtain ⟨ρ, ⟨hρ, hd, _⟩, _⟩ := existsUnique_lift p (artin p z) g hc he
  exact ⟨ρ, hρ, hd⟩

/-- Reciprocity for integral separated schemes of finite type over the
integers, with no regularity assumption. -/
def reciprocity : Classes p →+ B := (exists_reciprocity p z).choose

theorem continuous_reciprocity : Continuous (reciprocity p z) :=
  (exists_reciprocity p z).choose_spec.1

@[simp]
theorem reciprocity_cycles (d : ZeroCycle X) : reciprocity p z (cycles p d) = artin p z d :=
  (exists_reciprocity p z).choose_spec.2 d

theorem reciprocity_point (x : closedPoints X) :
    let := p.arithmetic_finite_residueField x
    reciprocity p z (cycles p (ZeroCycle.point x)) = Additive.ofMul (closedPointFrobenius z x) :=
  (reciprocity_cycles p z _).trans (artin_point p z x)

/-- Kerz–Schmidt, §7. The values on closed points determine the
continuous reciprocity homomorphism uniquely. -/
theorem existsUnique_reciprocity :
    ∃! ρ : Classes p →+ B, Continuous ρ ∧ ∀ x : closedPoints X,
      let := p.arithmetic_finite_residueField x
      ρ (cycles p (ZeroCycle.point x)) = Additive.ofMul (closedPointFrobenius z x) := by
  refine ⟨reciprocity p z, ⟨continuous_reciprocity p z, reciprocity_point p z⟩, ?_⟩
  rintro ρ ⟨hc, he⟩
  have : T2Space B := (inferInstance : T2Space (TopologicalAbelianization π₁ᵉᵗ(z)))
  exact continuous_hom_ext p hc (continuous_reciprocity p z)
    fun x ↦ (he x).trans (reciprocity_point p z x).symm

theorem component_le_reciprocity_ker :
    AddSubgroup.connectedComponentOfZero (Classes p) ≤ (reciprocity p z).ker := by
  intro x hx
  have : TotallyDisconnectedSpace (TopologicalAbelianization π₁ᵉᵗ(z)) :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)
  have he := (continuous_reciprocity p z).mapsTo_connectedComponent 0 hx
  rw [map_zero, connectedComponent_eq_singleton, Set.mem_singleton_iff] at he
  exact he

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
