/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.RealBoundary
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ChowNorm
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ArithmeticSequence

/-! # Cycle reciprocity for proper arithmetic schemes -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [IsProper p] (z : Spec (.of Ω) ⟶ X)

local notation "ρ" => reciprocity p z
local notation "q" => QuotientAddGroup.mk' (realInertia z)

/-- The cycle map modulo complex conjugations, defined even on singular
integral proper schemes. -/
def chowReciprocity : IntegerChowZero p →+ RealSplitAbelian z :=
  (QuotientAddGroup.lift (boundary p) ((q).comp ρ) (by
    intro a ha
    exact (QuotientAddGroup.eq_zero_iff _).mpr (by
      rw [← boundary_map_closure p z]
      exact AddSubgroup.le_topologicalClosure _ ⟨a, ha, rfl⟩))).comp
        (chowEquiv p).symm.toAddMonoidHom

@[simp]
theorem chowReciprocity_toChowZero (a : Classes p) :
    chowReciprocity p z (toChowZero p a) = q (ρ a) := by
  simp only [chowReciprocity, toChowZero, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom, AddEquiv.symm_apply_apply]
  rfl

@[simp]
theorem chowReciprocity_classOf (d : ZeroCycle X) :
    chowReciprocity p z (IntegerChowZero.classOf p d) = q (artin p z d) := by
  rw [← toChowZero_cycles, chowReciprocity_toChowZero, reciprocity_cycles]

theorem chowReciprocity_point (x : closedPoints X) :
    let := p.arithmetic_finite_residueField x
    chowReciprocity p z (IntegerChowZero.classOf p (ZeroCycle.point x)) =
      q (Additive.ofMul (closedPointFrobenius z x)) := by
  rw [chowReciprocity_classOf, artin_point]

theorem chowReciprocity_unique (θ : IntegerChowZero p →+ RealSplitAbelian z)
    (hθ : ∀ d, θ (IntegerChowZero.classOf p d) = q (artin p z d)) :
    θ = chowReciprocity p z :=
  IntegerChowZero.hom_ext p fun x => (hθ (ZeroCycle.point x)).trans
    (chowReciprocity_classOf p z _).symm

namespace ArithmeticSequence

variable {p z} (hs : ArithmeticSequence p z)

include hs

theorem boundary_map : (boundary p).map ρ = realInertia z := by
  have hc := AddSubgroup.isClosed_of_isOpen ((boundary p).map ρ)
    (hs.isOpenMap _ (isOpen_boundary p))
  rw [← boundary_map_closure p z]
  exact le_antisymm (AddSubgroup.le_topologicalClosure _)
    (AddSubgroup.topologicalClosure_minimal _ le_rfl hc)

theorem comap_realInertia : (realInertia z).comap ρ = boundary p := by
  rw [← hs.boundary_map, AddSubgroup.comap_map_eq, hs.kernel,
    sup_of_le_left (component_le_boundary p)]

theorem chowReciprocity_bijective : Function.Bijective (chowReciprocity p z) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a, rfl⟩ := toChowZero_surjective p x
    rw [chowReciprocity_toChowZero] at hx
    rw [← AddMonoidHom.mem_ker, toChowZero_ker, ← hs.comap_realInertia]
    change ρ a ∈ realInertia z
    exact (QuotientAddGroup.eq_zero_iff (ρ a)).mp hx
  · intro x
    obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective (realInertia z) x
    obtain ⟨a, rfl⟩ := hs.surjective b
    exact ⟨_, chowReciprocity_toChowZero p z a⟩

end ArithmeticSequence

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
