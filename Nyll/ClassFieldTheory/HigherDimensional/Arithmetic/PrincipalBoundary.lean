/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.BoundaryClasses
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.RelativePrincipal

/-! # Principal units have trivial interior divisor -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

variable (U : Set (HeightOneSpectrum (𝓞 K)))

theorem localPrincipal_le_boundaryClasses (v : HeightOneSpectrum (𝓞 K)) :
    localPrincipal K U v ≤ boundaryClasses K U := by
  rw [localPrincipal, Subgroup.map_le_iff_le_comap]
  refine le_trans (Subgroup.map_mono
    (ClassFieldTheory.rayLocalHigherUnitGroup_antitone v zero_le_one)) ?_
  refine le_trans (localUnits_le K Set.univ v trivial) ?_
  rintro _ ⟨a, ha, rfl⟩
  refine ⟨a, ?_, rfl⟩
  change divisor K U (IdeleGroup.finiteCoordinates a) = 1
  exact (divisor_eq_one_iff K U _).mpr
    (fun w _ => ((mem_interiorUnits K Set.univ a).mp ha).2.1 w)

open CategoryTheory AlgebraicGeometry

variable {R T : Scheme.{u}} (j : T ⟶ Spec (.of (𝓞 K)))
    (g : T ⟶ R)

theorem relativeUnits_le_boundaryClasses :
    relativeUnits K j g ≤ boundaryClasses K (places K (Set.range j)) :=
  (relativeUnits_le_iff K j g _).mpr fun v _ => localPrincipal_le_boundaryClasses K _ v

theorem relativeUnits_eq_bot (hj : Surjective j) :
    relativeUnits K j g = ⊥ := by
  apply bot_unique
  apply (relativeUnits_le_iff K j g _).mpr
  intro v _
  exact (localPrincipal_eq_bot K _ v (hj.surj _)).le

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
