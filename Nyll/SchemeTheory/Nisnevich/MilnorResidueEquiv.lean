/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorResidueEquivDvr
public import Nyll.SchemeTheory.Nisnevich.MilnorResidueEquivNorm
public import Nyll.SchemeTheory.Nisnevich.MilnorResidueEquivNormalization

/-! # Isomorphism invariance of the one-dimensional residue

Transport the local rings of each branch and the finite residual
extensions simultaneously. The norm identity is used only in the target
weight. In target weights zero and one this yields unconditional formulas.
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open IsLocalRing Stacks.Chow

namespace ResidueEquiv

variable {A B F E : Type u} [CommRing A] [CommRing B] [Field F] [Field E]
    [Algebra A F] [Algebra B E] (e : A ≃+* B) (f : F ≃+* E)
    (h : (algebraMap B E).comp e.toRingHom = f.toRingHom.comp (algebraMap A F))

open Stacks.Normalization

attribute [local instance] SemilocalDvrFamily.finite_index SemilocalDvrFamily.commRing
  SemilocalDvrFamily.isDomain SemilocalDvrFamily.isDiscreteValuationRing
  SemilocalDvrFamily.algebraBase SemilocalDvrFamily.isLocalHom
  SemilocalDvrFamily.algebraFractionField SemilocalDvrFamily.isScalarTower
  SemilocalDvrFamily.isFractionRing SemilocalDvrFamily.moduleFiniteResidueField

variable [IsDomain A] [IsDomain B] [IsLocalRing A] [IsLocalRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [IsFractionRing A F] [IsFractionRing B E]
    (da : ringKrullDim A = 1) (db : ringKrullDim B = 1) {n : ℕ}

local notation "N" => normalizationDvrFamily A F da
local notation "M" => normalizationDvrFamily B E db

/-- Correspondence of branches of the normalized local curves. -/
def branch : (N).Index ≃ (M).Index := indices e f h

/-- Isomorphism of the associated discrete valuation rings. -/
def dvrIso (m : (N).Index) : (N).Dvr m ≃+* (M).Dvr (branch e f h da db m) :=
  localEquiv e f h m

theorem branch_comp (hn : IsNormNatural.{u} n) (m : (N).Index) (a : K F (n + 1)) :
    map (ResidueField.mapEquiv e).toRingHom n (oneDimResidueAt A F da m n a) =
      oneDimResidueAt B E db (branch e f h da db m) n (map f.toRingHom (n + 1) a) := by
  let g := dvrIso e f h da db m
  have he : ∀ z, g (algebraMap A _ z) = algebraMap B _ (e z) := localEquiv_base e f h m
  have hf : (algebraMap _ E).comp g.toRingHom = f.toRingHom.comp (algebraMap _ F) :=
    localEquiv_fraction e f h m
  unfold oneDimResidueAt
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
  exact (hn (ResidueField.mapEquiv e) (ResidueField.mapEquiv g) (residueField_square e g he)
    _).trans (congrArg (fieldNorm _ _ n) (tame g f hf a))

include h in
theorem oneDim (hn : IsNormNatural.{u} n) (a : K F (n + 1)) :
    map (ResidueField.mapEquiv e).toRingHom n (oneDimResidue A F da n a) =
      oneDimResidue B E db n (map f.toRingHom (n + 1) a) := by
  let := Fintype.ofFinite (N).Index
  let := Fintype.ofFinite (M).Index
  rw [oneDimResidue, oneDimResidue, AddMonoidHom.finsetSum_apply, AddMonoidHom.finsetSum_apply,
    map_sum]
  exact Fintype.sum_equiv (branch e f h da db) _ _ (fun m => branch_comp e f h da db hn m a)

end ResidueEquiv

end AlgebraicGeometry.RingMilnor
