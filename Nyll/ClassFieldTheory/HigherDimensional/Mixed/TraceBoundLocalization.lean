/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundOrder

/-! # Restriction of the generic point to a principal trace chart -/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X C : Scheme.{u}} {V : X.Opens}
    (g : C ⟶ X) (x : C) (hx : g x ∈ V) (hV : IsAffineOpen V)
    (f : Γ(X, V))

local notation "A" => X.presheaf.obj (Opposite.op V)
local notation "D" => X.presheaf.obj (Opposite.op (X.basicOpen f))

/-- Geometric meaning of evaluating the trace equation in the curve stalk. -/
theorem spec_traceGerm_fromSpec :
    Spec.map (CommRingCat.ofHom (traceGerm g x hx)) ≫ hV.fromSpec =
      C.fromSpecStalk x ≫ g := by
  change Spec.map (X.presheaf.germ V (g x) hx ≫ g.stalkMap x) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, ← Scheme.SpecMap_stalkMap_fromSpecStalk,
    ← hV.fromSpecStalk_eq_fromSpecStalk hx]
  rfl

/-- If the equation survives in a field over the stalk, its point factors
through the principal open, with the given algebra structure on the chart. -/
theorem exists_traceGerm_localization {K : Type u} [Field K]
    (i : C.presheaf.stalk x →+* K) (hf : i (traceGerm g x hx f) ≠ 0) :
    letI := (i.comp (traceGerm g x hx)).toAlgebra
    ∃ _ : Algebra D K, IsScalarTower A D K ∧
      Spec.map (CommRingCat.ofHom (algebraMap D K)) ≫ (hV.basicOpen f).fromSpec =
        Spec.map (CommRingCat.ofHom i) ≫ C.fromSpecStalk x ≫ g := by
  let := (i.comp (traceGerm g x hx)).toAlgebra
  have : IsLocalization.Away f D := hV.isLocalization_basicOpen f
  have hu : IsUnit ((i.comp (traceGerm g x hx)) f) := isUnit_iff_ne_zero.mpr hf
  let d : D →+* K := IsLocalization.Away.lift f hu
  let := d.toAlgebra
  have he : d.comp (algebraMap A D) = i.comp (traceGerm g x hx) :=
    IsLocalization.Away.lift_comp f hu
  refine ⟨d.toAlgebra, IsScalarTower.of_algebraMap_eq' he.symm, ?_⟩
  rw [← hV.map_fromSpec (hV.basicOpen f) (homOfLE (X.basicOpen_le f)).op,
    ← spec_traceGerm_fromSpec g x hx hV, ← Category.assoc, ← Category.assoc,
    ← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun a => Spec.map a ≫ hV.fromSpec) (CommRingCat.hom_ext he)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
