/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Boundary

/-! # The idèle coordinates of §7 for arithmetic curves -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

variable (U : Set (HeightOneSpectrum (𝓞 K)))

local notation "I" => IdeleGroup K
local notation "C" => IdeleClassGroup K
local notation "V" => HeightOneSpectrum (𝓞 K)

/-- At a missing place one keeps the full completion group. At an interior
place one keeps only the coefficient of the corresponding closed point. -/
abbrev Coordinates := InfiniteIdeleGroup K × Boundary K U × Divisors K U

/-- Extract all three coordinates simultaneously. -/
def coordinates : I →ₜ* Coordinates K U where
  toMonoidHom := IdeleGroup.infinitePart.prod
    (((boundary K U).toMonoidHom.prod (divisor K U)).comp IdeleGroup.finiteCoordinates)
  continuous_toFun := IdeleGroup.continuous_infinitePart.prodMk
    (((boundary K U).continuous.prodMk (continuous_divisor K U)).comp
      IdeleGroup.continuous_finiteCoordinates)

theorem coordinates_apply (a : I) :
    coordinates K U a = (IdeleGroup.infinitePart a,
      boundary K U (IdeleGroup.finiteCoordinates a),
      divisor K U (IdeleGroup.finiteCoordinates a)) := rfl

theorem coordinates_ker : (coordinates K U).toMonoidHom.ker = interiorUnits K U := by
  ext a
  change coordinates K U a = (1, 1, 1) ↔ _
  rw [coordinates_apply, Prod.mk.injEq, Prod.mk.injEq, divisor_eq_one_iff, mem_interiorUnits]
  constructor
  · rintro ⟨hi, hb, hd⟩
    have he (v : V) (hv : v ∉ U) : IdeleGroup.finiteCoordinates a v = 1 :=
      congrFun hb ⟨v, hv⟩
    refine ⟨hi, ?_, he⟩
    intro v
    by_cases hv : v ∈ U
    · exact hd v hv
    · change IdeleGroup.finiteCoordinates a v ∈ (v.adicCompletionIntegers K).units
      rw [he v hv]
      exact Subgroup.one_mem _
  · rintro ⟨hi, hf, hb⟩
    exact ⟨hi, funext (fun v => hb v.val v.property), fun v _ => hf v⟩

/-- A continuous section. The correction changes only the missing finite
coordinates, so the chosen valuation vector is preserved on the interior. -/
def coordinateSection (hU : Uᶜ.Finite) (x : Coordinates K U) : I :=
  let a := divisorSection K U x.2.2
  IdeleGroup.ofComponents x.1 (boundarySection K U hU (x.2.1 / boundary K U a) * a)

theorem continuous_coordinateSection (hU : Uᶜ.Finite) : Continuous (coordinateSection K U hU) := by
  have hc : Continuous (fun x : Coordinates K U => divisorSection K U x.2.2) :=
    (show Continuous (divisorSection K U) from continuous_of_discreteTopology).comp
      continuous_snd.snd
  exact IdeleGroup.continuous_ofComponents.comp
    (continuous_fst.prodMk (((continuous_boundarySection K U hU).comp
      (continuous_snd.fst.div' ((boundary K U).continuous.comp hc))).mul hc))

@[simp]
theorem coordinates_section (hU : Uᶜ.Finite) (x : Coordinates K U) :
    coordinates K U (coordinateSection K U hU x) = x := by
  rw [coordinates_apply]
  simp only [coordinateSection, IdeleGroup.infinitePart_ofComponents,
    IdeleGroup.finiteCoordinates_ofComponents, map_mul, boundary_boundarySection,
    div_mul_cancel, divisor_boundarySection, divisor_divisorSection, one_mul]

theorem isQuotientMap_coordinates (hU : Uᶜ.Finite) : IsQuotientMap (coordinates K U) :=
  IsQuotientMap.of_inverse (continuous_coordinateSection K U hU)
    (coordinates K U).continuous (coordinates_section K U hU)

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
