/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.NoetherianSpace
import Mathlib.AlgebraicGeometry.Noetherian
import StacksFrontier.AlgebraicGeometry.Algebraization.CurveThroughPoints

/-! # Joining closed points in a connected scheme by integral curves -/

public section

universe u

open TopologicalSpace

/-- In a preconnected Noetherian Jacobson space, a property of closed points
that propagates along each irreducible component propagates to all closed points.
Intersections of components can be tested at closed points by the Jacobson property. -/
theorem closedPoints_induction_of_preconnected {X : Type u} [TopologicalSpace X]
    [PreconnectedSpace X] [NoetherianSpace X] [JacobsonSpace X]
    {P : closedPoints X → Prop} (x : closedPoints X) (hx : P x)
    (step : ∀ (W : Set X), W ∈ irreducibleComponents X →
      ∀ a b : closedPoints X, a.val ∈ W → b.val ∈ W → P a → P b)
    (y : closedPoints X) : P y := by
  let part (Q : closedPoints X → Prop) :=
    ⋃₀ {W : Set X | W ∈ irreducibleComponents X ∧ ∃ a : closedPoints X, a.val ∈ W ∧ Q a}
  have hclosed (Q : closedPoints X → Prop) : IsClosed (part Q) :=
    (NoetherianSpace.finite_irreducibleComponents (α := X)).sep
      (fun W ↦ ∃ a : closedPoints X, a.val ∈ W ∧ Q a) |>.isClosed_sUnion
        (fun W hW ↦ isClosed_of_mem_irreducibleComponents W hW.1)
  have hmem (Q : closedPoints X → Prop) (a : closedPoints X) (ha : Q a) : a.val ∈ part Q :=
    ⟨irreducibleComponent a.val,
      ⟨irreducibleComponent_mem_irreducibleComponents _, a, mem_irreducibleComponent, ha⟩,
      mem_irreducibleComponent⟩
  let N : closedPoints X → Prop := fun a ↦ ¬ P a
  have hcover : Set.univ ⊆ part P ∪ part N := by
    intro z _
    let W := irreducibleComponent z
    have hW := irreducibleComponent_mem_irreducibleComponents z
    obtain ⟨r, hr, hc⟩ := nonempty_inter_closedPoints (Z := W)
      ⟨z, mem_irreducibleComponent⟩ isClosed_irreducibleComponent.isLocallyClosed
    by_cases h : P ⟨r, hc⟩
    · exact Or.inl ⟨W, ⟨hW, ⟨r, hc⟩, hr, h⟩, mem_irreducibleComponent⟩
    exact Or.inr ⟨W, ⟨hW, ⟨r, hc⟩, hr, h⟩, mem_irreducibleComponent⟩
  by_contra hy
  obtain ⟨z, _, hz⟩ := isPreconnected_closed_iff.mp isPreconnected_univ (part P) (part N)
    (hclosed P) (hclosed N) hcover ⟨x.val, trivial, hmem P x hx⟩ ⟨y.val, trivial, hmem N y hy⟩
  obtain ⟨r, ⟨hr, hr'⟩, hc⟩ := nonempty_inter_closedPoints ⟨z, hz⟩
    ((hclosed P).inter (hclosed N)).isLocallyClosed
  obtain ⟨W, ⟨hW, a, ha, hpa⟩, hrW⟩ := hr
  obtain ⟨V, ⟨hV, b, hb, hnb⟩, hrV⟩ := hr'
  exact hnb (step V hV ⟨r, hc⟩ b hrV hb (step W hW a ⟨r, hc⟩ ha hrW hpa))

open CategoryTheory

namespace AlgebraicGeometry

/-- Any two closed points of a connected scheme of finite type over a field
can be joined by a chain of integral curves over that field. -/
theorem eqvGen_closedPoints_curve {k : Type u} [Field k] {X : Scheme.{u}}
    [PreconnectedSpace X] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    (x y : closedPoints X) :
    Relation.EqvGen (fun a b : closedPoints X ↦
      ∃ Z : IrreducibleCloseds X, topologicalKrullDim (Z : Set X) = 1 ∧
        a.val ∈ Z ∧ b.val ∈ Z) x y := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := IsNoetherian.mk
  have : JacobsonSpace X := LocallyOfFiniteType.jacobsonSpace p
  refine closedPoints_induction_of_preconnected (P := Relation.EqvGen _ x) x (.refl _) ?_ y
  intro W hW a b ha hb h
  by_cases hab : a = b
  · exact hab ▸ h
  let Z : IrreducibleCloseds X := ⟨W, hW.1, isClosed_of_mem_irreducibleComponents W hW⟩
  exact .trans x a b h (.rel a b
    (Stacks.Algebraization.CurveThroughPoints.exists_dim_one_of_mem p Z
      ha hb a.property b.property (fun e ↦ hab (Subtype.ext e))))

end AlgebraicGeometry
