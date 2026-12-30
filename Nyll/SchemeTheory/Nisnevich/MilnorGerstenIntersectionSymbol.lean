/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenCyclic
public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenDetRestriction
public import StacksFrontier.AlgebraicGeometry.Chow.Symbols.Basic

/-! # The intersection formula for the determinant symbol of a curve -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Module.FiniteLength
open scoped TensorProduct

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten.Det

variable {R : Type u} [CommRing R] [IsLocalRing R]

local notation "k" => ResidueField R
local notation "δ" => Module.FiniteLength.determinant R
local notation "ℓ" => moduleLength R

variable {S : Type u} [CommRing S] [Algebra R S]

/-- The submodule used to define the symbol on the quotient curve. -/
abbrev productRange (S : Type u) [CommRing S] [Algebra R S] (y z : R) : Submodule S S :=
  LinearMap.range ((LinearMap.lsmul S S (algebraMap R S y)).comp
    (LinearMap.lsmul S S (algebraMap R S z)))

variable {x y z : R}

omit [IsLocalRing R] in
theorem productRange_vanishes (hs : Function.Surjective (algebraMap R S))
    (hx : ∀ a, algebraMap R S a = 0 ↔ x ∣ a) (y z a : R) :
    algebraMap R S a ∈ productRange S y z ↔ ∃ u v, a = x * u + (y * z) * v := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨v, rfl⟩ := hs t
    change algebraMap R S y * (algebraMap R S z * algebraMap R S v) = _ at ht
    obtain ⟨u, hu⟩ := (hx (a - y * z * v)).mp (by
      rw [map_sub, map_mul, map_mul, mul_assoc, ht, sub_self])
    exact ⟨u, v, sub_eq_iff_eq_add.mp hu⟩
  · rintro ⟨u, v, rfl⟩
    refine ⟨algebraMap R S v, ?_⟩
    change algebraMap R S y * (algebraMap R S z * algebraMap R S v) = _
    rw [map_add, (hx _).mpr ⟨u, rfl⟩, zero_add, map_mul, map_mul, mul_assoc]

/-- Interpret the quotient module used in the one-dimensional determinant formula
as the pairwise intersection with a product in the ambient ring. -/
def productSlice (hs : Function.Surjective (algebraMap R S))
    (hx : ∀ a, algebraMap R S a = 0 ↔ x ∣ a)
    (h : IsFiniteLength R (S ⧸ productRange S y z)) :
    Slice x (y * z) (S ⧸ productRange S y z) where
  q := ((productRange S y z).mkQ.restrictScalars R).comp (Algebra.linearMap R S)
  surj := (productRange S y z).mkQ_surjective.comp hs
  vanishes := by
    intro a
    change Submodule.Quotient.mk (p := productRange S y z) (algebraMap R S a) = 0 ↔ _
    rw [Submodule.Quotient.mk_eq_zero, productRange_vanishes hs hx]
  finite := h

omit [IsLocalRing R] in
theorem quotientPhi_restrict (S : Type u) [CommRing S] [Algebra R S] (y z : R) :
    (periodicQuotientPhi (LinearMap.lsmul S S (algebraMap R S y))
      (LinearMap.lsmul S S (algebraMap R S z)) (range_lsmul_comp_comm _ _)).restrictScalars R =
      LinearMap.lsmul R (S ⧸ productRange S y z) y := by
  refine LinearMap.ext fun p => ?_
  induction p using Submodule.Quotient.induction_on with
  | _ a =>
    change Submodule.Quotient.mk (p := productRange S y z) (algebraMap R S y • a) =
      y • Submodule.Quotient.mk a
    rw [Submodule.Quotient.mk_smul, IsScalarTower.algebraMap_smul]

omit [IsLocalRing R] in
theorem quotientPsi_restrict (S : Type u) [CommRing S] [Algebra R S] (y z : R) :
    (periodicQuotientPsi (LinearMap.lsmul S S (algebraMap R S y))
      (LinearMap.lsmul S S (algebraMap R S z)) (range_lsmul_comp_comm _ _)).restrictScalars R =
      LinearMap.lsmul R (S ⧸ productRange S y z) z := by
  refine LinearMap.ext fun p => ?_
  induction p using Submodule.Quotient.induction_on with
  | _ a =>
    change Submodule.Quotient.mk (p := productRange S y z) (algebraMap R S z • a) =
      z • Submodule.Quotient.mk a
    rw [Submodule.Quotient.mk_smul, IsScalarTower.algebraMap_smul]

variable [IsNoetherianRing S] [IsLocalRing S] [IsLocalHom (algebraMap R S)]
    (hκ : Function.Bijective (ResidueField.map (algebraMap R S)))
    (hs : Function.Surjective (algebraMap R S))
    (hx : ∀ a, algebraMap R S a = 0 ↔ x ∣ a)
    (hd : ringKrullDim S = 1)

include hs hx in
theorem moduleSymbol_intersection (hy : IsSMulRegular S (algebraMap R S y))
    (hz : IsSMulRegular S (algebraMap R S z)) :
    IsIntersectionSymbol x y z
      (Units.map (RingEquiv.ofBijective (ResidueField.map (algebraMap R S)) hκ).symm.toMonoidHom
        (moduleSymbol _ _ hy hz ((Module.supportDim_self_eq_ringKrullDim S).trans hd))) := by
  have h := isFiniteLength_ring_quotient_mul _ _ hy hz hd
  have e := exact_ring_mul_left_right (algebraMap R S y) (algebraMap R S z) hz
  have f := exact_ring_mul_right_left (algebraMap R S y) (algebraMap R S z) hy
  let A := productSlice (y := y) (z := z) hs hx (isFiniteLength_restrictScalars hκ h)
  refine ⟨S ⧸ productRange S y z, inferInstance, inferInstance, A, ?_⟩
  rw [← quotientPhi_restrict, ← quotientPsi_restrict]
  exact ⟨e, f, (periodic_restrict hκ _ _ e f h).symm⟩

include hs hx hd hκ in
theorem exists_slice (hy : IsSMulRegular S (algebraMap R S y)) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : Module R M), Nonempty (Slice x y M) := by
  have hz : IsSMulRegular S (algebraMap R S 1) := by
    rw [map_one]
    exact Units.isSMulRegular S 1
  obtain ⟨M, _, _, A, _⟩ := moduleSymbol_intersection hκ hs hx hd hy hz
  exact ⟨M, inferInstance, inferInstance, ⟨(mul_one y) ▸ A⟩⟩

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Det
