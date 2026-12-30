/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.IncidentCurve
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TestCharacter
public import Nyll.EtaleFundamentalGroups.Frobenius.Smooth

/-! # Detecting open subgroups by points and curves

Kerz–Schmidt, Lemma 8.4, over finite fields. The test by curves
requires positive dimension. The point and class group tests apply
also to the spectrum of a finite field.
-/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p] [IsSeparated p]
    (z : Spec (.of Ω) ⟶ X)

local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "ρ" => reciprocity p z

/-- Geometric reciprocity has dense image, also before any bound
on the ramification of curves is imposed. -/
theorem dense_reciprocity : DenseRange ρ :=
  reciprocity_dense_of_fieldFrobenius p z (dense_fieldFrobeniusElements_smooth p z)

/-- Multiples of the individual point classes form a dense set, even
without taking finite sums. -/
theorem dense_closed_point_multiples :
    Dense {g : Additive G | ∃ (x : closedPoints X) (n : ℤ),
      ρ (n • cycles p (ZeroCycle.point x)) = g} := by
  have hd := (TopologicalAbelianization.surjective_mk π₁ᵉᵗ(z)).denseRange.dense_image
    QuotientGroup.continuous_mk (dense_fieldFrobeniusElements_smooth p z)
  have hd' : Dense (Additive.ofMul '' (TopologicalAbelianization.mk π₁ᵉᵗ(z) ''
      fieldFrobeniusElements z)) :=
    Additive.ofMul.surjective.denseRange.dense_image continuous_ofMul hd
  apply Dense.mono _ hd'
  rintro _ ⟨_, ⟨a, ⟨E, _, _, x, hx⟩, rfl⟩, rfl⟩
  have := LocallyOfFiniteType.jacobsonSpace p
  have := ZeroCycle.isFinite_fieldPoint p x
  let u : closedPoints (Spec (.of E)) :=
    ⟨IsLocalRing.closedPoint E, IsLocalRing.isClosed_singleton_closedPoint E⟩
  refine ⟨x.onClosedPoints u, x.residueDegree u.val, ?_⟩
  rw [hx.abelian, ← reciprocity_fieldClass p z x]
  change _ = ρ (cycles p (ZeroCycle.push x (ZeroCycle.point u)))
  rw [ZeroCycle.push_point, map_nsmul, natCast_zsmul]

private theorem open_le_of_dense {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] (M N : OpenAddSubgroup A) {S : Set A} (hd : Dense S)
    (h : ∀ x ∈ S, x ∈ M → x ∈ N) : M ≤ N := by
  intro g hg
  by_contra hn
  obtain ⟨a, ha, hm, hn'⟩ :=
    hd.exists_mem_open (M.isOpen.inter N.isClosed.isOpen_compl) ⟨g, hg, hn⟩
  exact hn' (h a ha hm)

variable [QuasiCompact p]

/-- In positive dimension a single normalized branch supplies the
class of a closed point with multiplicity one. -/
theorem exists_fromCurve_point (hd : 0 < topologicalKrullDim X)
    (x : closedPoints X) :
    ∃ (C : ClosedCurve p) (a : CurveClasses C.base),
      fromCurve p C a = cycles p (ZeroCycle.point x) := by
  have := p.finite_residueField_of_closed x
  have := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨C, y, hy⟩ := exists_incident_curve p hd (E := X.residueField x.val)
    (X.fromSpecResidueField x.val)
  have := LocallyOfFiniteType.jacobsonSpace C.base
  have := ZeroCycle.isFinite_fieldPoint C.base y
  refine ⟨C, curveCycles C.base (ZeroCycle.fieldPoint y), ?_⟩
  rw [fromCurve_cycles, ← ZeroCycle.fieldPoint_comp]
  change fieldClass p (E := X.residueField x.val) (y ≫ C.inclusion) = _
  rw [hy, fieldClass_fromSpecResidueField]

/-- The three inclusion tests of Lemma 8.4, with inverse images on the
class group, integer multiples of points, and normalized curves. -/
@[expose] def DetectsOpen {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    (f : Classes p →+ A) : Prop :=
  ∀ M N : OpenAddSubgroup A,
    (M ≤ N ↔ M.toAddSubgroup.comap f ≤ N.toAddSubgroup.comap f) ∧
    (M ≤ N ↔ ∀ (x : closedPoints X) (n : ℤ),
      f (n • cycles p (ZeroCycle.point x)) ∈ M →
      f (n • cycles p (ZeroCycle.point x)) ∈ N) ∧
    (0 < topologicalKrullDim X →
      (M ≤ N ↔ ∀ (C : ClosedCurve p) (a : CurveClasses C.base),
        f (fromCurve p C a) ∈ M → f (fromCurve p C a) ∈ N))

private theorem detectsOpen_of_dense {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] (f : Classes p →+ A)
    (hd : Dense {g : A | ∃ (x : closedPoints X) (n : ℤ),
      f (n • cycles p (ZeroCycle.point x)) = g}) : DetectsOpen p f := by
  intro M N
  have hp : M ≤ N ↔ ∀ (x : closedPoints X) (n : ℤ),
      f (n • cycles p (ZeroCycle.point x)) ∈ M →
      f (n • cycles p (ZeroCycle.point x)) ∈ N := by
    refine ⟨fun h _ _ ha ↦ h ha, ?_⟩
    intro h
    apply open_le_of_dense M N hd
    rintro _ ⟨x, n, rfl⟩
    exact h x n
  refine ⟨⟨fun h _ ha ↦ h ha, fun h ↦ hp.mpr (fun _ _ ha ↦ h ha)⟩, hp, fun hdim ↦ ?_⟩
  refine ⟨fun h _ _ ha ↦ h ha, fun h ↦ hp.mpr ?_⟩
  intro x n
  obtain ⟨C, a, ha⟩ := exists_fromCurve_point p hdim x
  rw [← ha, ← map_zsmul]
  exact h _ _

/-- Kerz–Schmidt 8.4 for separated smooth integral varieties over finite fields. -/
theorem reciprocity_detectsOpen : DetectsOpen p ρ :=
  detectsOpen_of_dense p ρ (dense_closed_point_multiples p z)

end HigherDimensionalClassFieldTheory.Wiesend
