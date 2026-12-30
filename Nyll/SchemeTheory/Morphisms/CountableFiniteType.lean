/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Properties
import StacksFrontier.AlgebraicGeometry.Size.Affine
import StacksFrontier.AlgebraicGeometry.Size.FiniteType

/-! # Countability of the point and curve indices in arithmetic class field theory -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry

variable {R : Type u} [CommRing R] [Countable R] [IsNoetherianRing R]
  {X : Scheme.{u}} (p : X ⟶ Spec (.of R)) [LocallyOfFiniteType p] [QuasiCompact p]

include p

/-- The opens of a finite type scheme over a countable Noetherian ring
are countable in number, without an affineness or separatedness assumption. -/
theorem Scheme.Hom.countable_opens_of_finiteType : Countable X.Opens := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsNoetherian X := ⟨⟩
  have h : (Spec (.of R)).size ≤ Cardinal.aleph0 := by
    rw [Scheme.size_of_isAffine,
      Cardinal.mk_congr (Scheme.ΓSpecIso (.of R)).commRingCatIsoToRingEquiv.toEquiv]
    exact max_le le_rfl (Cardinal.mk_le_aleph0 (α := R))
  have : Countable X.affineOpens := Cardinal.mk_le_aleph0_iff.mp <|
    (Scheme.mk_affineOpens_le_size X).trans ((Scheme.size_le_of_locallyOfFiniteType p).trans h)
  apply Function.Surjective.countable
    (f := fun s : Finset X.affineOpens ↦ ⨆ W ∈ s, W.val)
  intro U
  obtain ⟨s, hs, he⟩ := (isCompact_iff_finite_and_eq_biUnion_affineOpens (X := X)).mp
    (NoetherianSpace.isCompact (U : Set X))
  exact ⟨hs.toFinset, by rw [he]; simp only [Set.Finite.mem_toFinset, Opens.iSup_mk,
      Opens.carrier_eq_coe, Set.iUnion_coe_set]⟩

/-- In particular the set of all closed subsets, hence also the set of
integral closed curves, is countable. -/
theorem Scheme.Hom.countable_closeds_of_finiteType : Countable (Closeds X) := by
  have := p.countable_opens_of_finiteType
  exact Function.Injective.countable (f := fun C : Closeds X ↦ C.compl)
    (fun _ _ e ↦ SetLike.ext' (compl_injective (congrArg SetLike.coe e)))

/-- All points, including the generic points of the curves, form a countable set. -/
theorem Scheme.Hom.countable_points_of_finiteType : Countable X := by
  have := p.countable_closeds_of_finiteType
  apply Function.Injective.countable (f := fun x : X ↦
    (⟨closure {x}, isClosed_closure⟩ : Closeds X))
  intro x y e
  exact (inseparable_iff_closure_eq.mpr (congrArg SetLike.coe e)).eq

end AlgebraicGeometry
