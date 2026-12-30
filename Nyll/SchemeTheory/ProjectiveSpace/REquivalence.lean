/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.Basic

/-! # R-equivalence inside the fibres of a morphism -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

attribute [local instance] MvPolynomial.gradedAlgebra

local notation "PS(" K "," n ")" => Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)

variable {X Y Z : Scheme.{u}} {E : Type u} [Field E] {f : X ⟶ Y}
    {x y : Spec (.of E) ⟶ X}

/-- Two field-valued points are R-equivalent over the base if they are joined
by a chain of projective lines in their common fibre. The parameter field
is fixed throughout the chain. -/
inductive REquivalent (f : X ⟶ Y) :
    (Spec (.of E) ⟶ X) → (Spec (.of E) ⟶ X) → Prop
  /-- The empty chain at a point. -/
  | refl (x : Spec (.of E) ⟶ X) : REquivalent f x x
  /-- Two evaluations of a single projective line in the fibre. -/
  | line (m : PS(E,1) ⟶ X) (t : Spec (.of E) ⟶ Y)
      (hm : m ≫ f = ProjSpace.π E 1 ≫ t)
      (u v : Spec (.of E) ⟶ PS(E,1))
      (hu : u ≫ ProjSpace.π E 1 = 𝟙 _) (hv : v ≫ ProjSpace.π E 1 = 𝟙 _) :
      REquivalent f (u ≫ m) (v ≫ m)
  /-- Concatenate two chains at their common endpoint. -/
  | trans {x y z : Spec (.of E) ⟶ X} : REquivalent f x y → REquivalent f y z → REquivalent f x z

/-- R-equivalence only joins points of the same fibre. -/
theorem REquivalent.comp_eq (h : REquivalent f x y) : x ≫ f = y ≫ f := by
  induction h with
  | refl => rfl
  | line m t hm u v hu hv =>
    rw [Category.assoc, Category.assoc, hm, ← Category.assoc, hu, ← Category.assoc v, hv]
  | trans _ _ a b => exact a.trans b

/-- Reverse a chain by interchanging its endpoints at each step. -/
theorem REquivalent.symm (h : REquivalent f x y) : REquivalent f y x := by
  induction h with
  | refl => exact .refl _
  | line m t hm u v hu hv => exact .line m t hm v u hv hu
  | trans _ _ a b => exact b.trans a

/-- A commutative square takes chains to chains. -/
theorem REquivalent.map {W : Scheme.{u}} {g : Z ⟶ W} (h : REquivalent f x y)
    (a : X ⟶ Z) (b : Y ⟶ W) (e : a ≫ g = f ≫ b) :
    REquivalent g (x ≫ a) (y ≫ a) := by
  induction h with
  | refl => exact .refl _
  | line m t hm u v hu hv =>
    rw [Category.assoc, Category.assoc v]
    apply REquivalent.line (m ≫ a) (t ≫ b) _ u v hu hv
    rw [Category.assoc, e, ← Category.assoc, hm, Category.assoc]
  | trans _ _ s t => exact s.trans t

/-- Every nonempty fibre on field-valued points consists of a single
R-equivalence class, for every field and every point of the base. -/
def HasRTrivialFibers (f : X ⟶ Y) : Prop :=
  ∀ (E : Type u) [Field E] (x y : Spec (.of E) ⟶ X), x ≫ f = y ≫ f → REquivalent f x y

end AlgebraicGeometry
