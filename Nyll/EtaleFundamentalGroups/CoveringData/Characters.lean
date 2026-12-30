/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.Basic
public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic

/-! # Covering data with values in a common discrete group -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale.CoveringDatum

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) (T : Type v) [Group T] [TopologicalSpace T]

/-- Homomorphisms with a common target and compatibility at every point
of every curve. Remembering their values allows comparison by subtraction. -/
structure Characters where
  /-- Character at a finite-field-valued point. -/
  point : ∀ {F : Type u} [Field F] [Finite F], (Spec (.of F) ⟶ X) →
    Gal(SeparableClosure F/F) →ₜ* T
  /-- Character on a curve finite over the scheme. -/
  curve : ∀ {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ X) [IsFinite i]
    [SmoothOfRelativeDimension 1 (i ≫ p)] {A : Type u} [Field A] [IsSepClosed A]
    (w : Spec (.of A) ⟶ Y), π₁ᵉᵗ(w) →ₜ* T
  /-- Restriction to any point agrees along any choice of path. -/
  compat : ∀ {Y : Scheme.{u}} [IsIntegral Y] (i : Y ⟶ X) [IsFinite i]
    [SmoothOfRelativeDimension 1 (i ≫ p)] {A : Type u} [Field A] [IsSepClosed A]
    (w : Spec (.of A) ⟶ Y) {F : Type u} [Field F] [Finite F]
    (x : Spec (.of F) ⟶ Y) (s : fiber (Spec.algebraMap F (SeparableClosure F) ≫ x) ≅ fiber w),
    (curve i w).comp (repointedFieldPointGaloisHom F (SeparableClosure F) x w s) = point (x ≫ i)

namespace Characters

variable {p T} [DiscreteTopology T] (χ : Characters p T)

local notation "kerₒ" => ProCGroups.ProC.OpenNormalSubgroup.ker

/-- The associated covering datum forgets the labelling of the quotients. -/
def datum : CoveringDatum p where
  point x := kerₒ (χ.point x)
  curve := by
    intro Y _ i _ _ L _ _ w
    exact kerₒ (χ.curve i w)
  compat := by
    intro Y _ i _ _ L _ _ w F _ _ x s
    rw [← χ.compat i w x s]
    rfl

omit [Finite k] [IsIntegral X] in
/-- A commutative group of values gives abelian covering data. -/
theorem isAbelian [IsMulCommutative T] : χ.datum.IsAbelian := by
  intro C _ i _ _ L _ _ w
  let f := (χ.curve i w).toMonoidHom
  let e := QuotientGroup.quotientKerEquivRange f
  change IsMulCommutative (π₁ᵉᵗ(w) ⧸ f.ker)
  refine ⟨⟨fun a b ↦ e.injective ?_⟩⟩
  rw [map_mul, map_mul]
  exact Subtype.ext (mul_comm' (e a).val (e b).val)

end Characters

end AlgebraicGeometry.FiniteEtale.CoveringDatum
