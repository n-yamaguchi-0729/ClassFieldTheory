/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.InverseLimit
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.BoundaryPower
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Computing the Kato–Saito limit on the boundary powers -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open ProCGroups.InverseSystems

namespace HigherDimensionalClassFieldTheory.KatoSaito

variable {X : Scheme.{u}}

variable (U : X.Opens) (d : ℕ)

/-- The countable system along the powers of the reduced boundary. -/
def powerSystem : InverseSystem.{0, u + 1} (I := ℕ) :=
  (classSystem U d).reindex _ (boundaryPower_mono U)

instance (n : ℕ) : AddCommGroup ((powerSystem U d).X n) :=
  inferInstanceAs (AddCommGroup (Classes (boundaryPower U n).val d))

instance : IsAddGroupSystem (powerSystem U d) where
  map_zero {_ _} h := map_zero (transition (boundaryPower_mono U h) d)
  map_add {_ _} h := map_add (transition (boundaryPower_mono U h) d)
  map_neg {_ _} h := map_neg (transition (boundaryPower_mono U h) d)

/-- The Kato–Saito limit can be computed with a single sequence of
successive thickenings of the boundary. -/
def powerEquiv [IsNoetherian X] :
    classGroup U d ≃ₜ+ (powerSystem U d).inverseLimit where
  toHomeomorph := (classSystem U d).homeomorph_reindex_cofinal _
    (boundaryPower_mono U) directed_id (fun i => boundaryPower_cofinal U (OrderDual.ofDual i))
  map_add' _ _ := (powerSystem U d).ext (fun _ => rfl)

theorem powerEquiv_apply [IsNoetherian X] (x : classGroup U d) (n : ℕ) :
    (powerSystem U d).projection n (powerEquiv U d x) = projection U d (boundaryPower U n) x :=
  rfl

theorem powerEquiv_symm_apply [IsNoetherian X] (x : (powerSystem U d).inverseLimit)
    (n : ℕ) :
    projection U d (boundaryPower U n) ((powerEquiv U d).symm x) =
      (powerSystem U d).projection n x := by
  rw [← powerEquiv_apply, ContinuousAddEquiv.apply_symm_apply]

end HigherDimensionalClassFieldTheory.KatoSaito
