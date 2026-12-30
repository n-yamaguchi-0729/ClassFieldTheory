/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ComparisonModulus
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.BoundaryPower

/-! # Open conditions from powers of the boundary on an arithmetic curve -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory IsDedekindDomain
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.KatoSaito

open Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

variable (U : (Spec (CommRingCat.of (𝓞 K))).Opens)

local notation "P" => places K (U : Set (Spec (CommRingCat.of (𝓞 K))))
local notation "BI" => BoundaryIdeal K P

variable (hU : (U : Set (Spec (CommRingCat.of (𝓞 K)))).Nonempty)

local notation "C" => Additive (Wiesend.Arithmetic.Classes K P)

/-- The reduction modulo a finite ideal imposes no sign conditions at
real places. -/
def integerRayCondition (I : BI) : OpenAddSubgroup C :=
  let r := modulusReduction K P I.val I.property.1 I.property.2
  ⟨r.toMonoidHom.ker.toAddSubgroup, (isOpen_discrete {1}).preimage r.continuous⟩

theorem integerRayCondition_mono : Monotone (integerRayCondition K U) := by
  intro I J hij a ha
  change modulusReduction K P J.val J.property.1 J.property.2 a.toMul = 1
  rw [← mapModulusClasses_reduction K P I.val I.property.1 I.property.2
    hij J.property.1 J.property.2]
  exact (congrArg (mapModulusClasses K I.val hij I.property.1)
    (show modulusReduction K P I.val I.property.1 I.property.2 a.toMul = 1 from ha)).trans
    (map_one _)

/-- The `n + 1`-st thickening of the full reduced boundary. -/
def integerPowerCondition (n : ℕ) : OpenAddSubgroup C :=
  integerRayCondition K U ((boundaryIdealOrderIso K U hU).symm (boundaryPower U n))

theorem integerPowerCondition_antitone : Antitone (integerPowerCondition K U hU) :=
  fun _ _ h => integerRayCondition_mono K U
    ((boundaryIdealOrderIso K U hU).symm.monotone (boundaryPower_mono U h))

/-- A finite modulus suffices for every open condition when all infinite
places are complex. -/
theorem exists_integerPowerCondition_le [NumberField.IsTotallyComplex K]
    (W : OpenAddSubgroup C) : ∃ n, integerPowerCondition K U hU n ≤ W := by
  obtain ⟨I, hi, h, hw⟩ := exists_modulusReduction_ker_le K P
    W.toAddSubgroup.toSubgroup W.isOpen
  let e := boundaryIdealOrderIso K U hU
  let i : BI := ⟨I, hi, h⟩
  obtain ⟨n, hn⟩ := boundaryPower_cofinal U (e i)
  have hl : e.symm (boundaryPower U n) ≤ i := e.symm_apply_le.mpr hn
  exact ⟨n, (integerRayCondition_mono K U hl).trans
    (show integerRayCondition K U i ≤ W from fun _ ha => hw ha)⟩

end HigherDimensionalClassFieldTheory.KatoSaito
