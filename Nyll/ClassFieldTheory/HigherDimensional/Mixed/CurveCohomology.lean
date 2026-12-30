/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveRestriction
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.CurveWiesend
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ComparisonHenselian

/-! # Cohomology on a completed curve with a pulled-back ideal

The completion may be vertical or horizontal. Its class group at a fixed
ideal is the actual first Nisnevich cohomology of the relative Milnor sheaf.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed.CurveRestriction

open KatoSaito

attribute [local instance] IsVariety.toIsIntegral curveRayAddCommGroup
  discreteTopology_curveRayClasses ProCGroups.InverseSystems.instAddCommGroupAddInverseLimit

variable {X T : Scheme.{u}} {U : X.Opens}
    {f : T ⟶ U.toScheme} {m : CurveModel T}
    (r : CurveRestriction f m)

/-- The proper curve in the chosen extension of the finite map. -/
def completion : Scheme.{u} := by
  cases r with
  | @vertical _ D _ _ _ _ _ _ _ _ _ _ _ => exact D
  | horizontal K _ _ _ _ => exact Spec (.of (𝓞 K))

/-- The original normalized curve inside its completion. -/
def embedding : T ⟶ r.completion := by
  cases r with
  | vertical _ _ j _ _ _ => exact j
  | horizontal _ j _ _ _ => exact j

instance embedding_isOpenImmersion : IsOpenImmersion r.embedding := by
  cases r with
  | vertical _ _ j _ _ _ => exact inferInstanceAs (IsOpenImmersion j)
  | horizontal _ j _ _ _ => exact inferInstanceAs (IsOpenImmersion j)

/-- The extension to the ambient compactification. -/
def extension : r.completion ⟶ X := by
  cases r with
  | vertical _ _ _ g _ _ => exact g
  | horizontal _ _ g _ _ => exact g

theorem embedding_extension : r.embedding ≫ r.extension = f ≫ U.ι := by
  cases r with
  | vertical _ _ _ _ h _ => exact h
  | horizontal _ _ _ h _ => exact h

theorem preimage_open : r.extension ⁻¹ᵁ U = r.embedding.opensRange := by
  cases r with
  | vertical _ _ _ _ _ h => exact h
  | horizontal _ _ _ _ h => exact h

/-- Pullback of the ambient ideal, with all intersection multiplicities. -/
def inducedModulus (I : Modulus U) : Modulus r.embedding.opensRange :=
  curveModulus U r.embedding.opensRange r.extension r.preimage_open I

theorem inducedModulus_mono : Monotone r.inducedModulus :=
  curveModulus_mono U r.embedding.opensRange r.extension r.preimage_open

variable [IsIntegral T]

/-- Cycle classes in the first relative Nisnevich cohomology group. -/
def cycleMap (I : Modulus U) : ZeroCycle T →+ KatoSaito.Classes (r.inducedModulus I).val 1 := by
  cases r with
  | vertical _ d j g _ hg =>
    exact (projection j.opensRange 1 (curveModulus U j.opensRange g hg I)).comp (Curve.cycle d j)
  | horizontal K j g _ hg =>
    exact horizontalCycle K j (curveModulus U j.opensRange g hg I)

theorem cycleMap_surjective (I : Modulus U) : Function.Surjective (r.cycleMap I) := by
  cases r with
  | vertical _ d j g _ hg =>
    exact Curve.projection_cycle_surjective d j (curveModulus U j.opensRange g hg I)
  | horizontal K j g _ hg =>
    exact horizontalCycle_surjective K j (curveModulus U j.opensRange g hg I)

theorem transition_cycleMap {I J : Modulus U} (a : I ≤ J) (x : ZeroCycle T) :
    transition (I := (r.inducedModulus I).val) (J := (r.inducedModulus J).val)
      (r.inducedModulus_mono a) 1 (r.cycleMap I x) = r.cycleMap J x := by
  cases r with
  | vertical _ d j g _ hg =>
    exact transition_projection j.opensRange 1
      (I := curveModulus U j.opensRange g hg I) (J := curveModulus U j.opensRange g hg J)
      (curveModulus_mono U j.opensRange g hg a) (Curve.cycle d j x)
  | horizontal K j g _ hg =>
    exact horizontalCycle_transition K j (curveModulus_mono U j.opensRange g hg a) x

end HigherDimensionalClassFieldTheory.Wiesend.Mixed.CurveRestriction
