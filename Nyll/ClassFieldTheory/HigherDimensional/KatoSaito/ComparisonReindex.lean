/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ComparisonModulus
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.InverseLimit
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Computing cohomological class groups on the ordinary ideal index -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory IsDedekindDomain ProCGroups.InverseSystems
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.KatoSaito

open Wiesend.Arithmetic

variable (K : Type u) [Field K]

attribute [local instance] instAddCommGroupAddInverseLimit

variable (U : (Spec (CommRingCat.of (𝓞 K))).Opens)

local notation "P" => places K (U : Set (Spec (CommRingCat.of (𝓞 K))))
local notation "BI" => BoundaryIdeal K P

variable (hU : (U : Set (Spec (CommRingCat.of (𝓞 K)))).Nonempty)

local notation "σ" => OrderIso.dual (boundaryIdealOrderIso K U hU)

variable (d : ℕ)

/-- The same cohomological system indexed by ideals in the ring of integers. -/
def integerClassSystem : InverseSystem.{u, u + 1} (I := (BI)ᵒᵈ) :=
  (classSystem U d).reindex _ (σ).monotone

instance (i : (BI)ᵒᵈ) : AddCommGroup ((integerClassSystem K U hU d).X i) :=
  inferInstanceAs (AddCommGroup
    (Classes (specIdealSheafOrderIso (𝓞 K) (OrderDual.ofDual i).val) d))

instance (i : (BI)ᵒᵈ) : DiscreteTopology ((integerClassSystem K U hU d).X i) := ⟨rfl⟩

instance : IsAddGroupSystem (integerClassSystem K U hU d) where
  map_zero {_ _} h := map_zero (transition ((σ).monotone h) d)
  map_add {_ _} h := map_add (transition ((σ).monotone h) d)
  map_neg {_ _} h := map_neg (transition ((σ).monotone h) d)

/-- Reindexing is a homeomorphism, even without a finiteness assertion. -/
def integerReindexEquiv : classGroup U d ≃ₜ+ (integerClassSystem K U hU d).inverseLimit where
  toHomeomorph := (classSystem U d).homeomorph_reindex_cofinal _
    (σ).monotone directed_id (fun i => ⟨(σ).symm i, ((σ).apply_symm_apply i).ge⟩)
  map_add' _ _ := (integerClassSystem K U hU d).ext (fun _ => rfl)

theorem integerReindexEquiv_apply (x : classGroup U d) (I : BI) :
    (integerClassSystem K U hU d).projection (OrderDual.toDual I) (integerReindexEquiv K U hU d x)
      = projection U d (boundaryIdealOrderIso K U hU I) x := rfl

theorem integerReindexEquiv_symm_apply (x : (integerClassSystem K U hU d).inverseLimit)
    (I : BI) :
    projection U d (boundaryIdealOrderIso K U hU I) ((integerReindexEquiv K U hU d).symm x)
      = (integerClassSystem K U hU d).projection (OrderDual.toDual I) x := by
  rw [← integerReindexEquiv_apply, ContinuousAddEquiv.apply_symm_apply]

end HigherDimensionalClassFieldTheory.KatoSaito
