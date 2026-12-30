/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.ArithmeticRegular
public import Mathlib.AlgebraicGeometry.Morphisms.Separated

/-! # Finite-field specialization of a fixed geometric point -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

/-- A fixed geometric point forces the equalizer in the category of
arithmetic schemes to have a closed point with finite residue field. -/
theorem exists_arithmetic_fixed_point {Y : Scheme.{u}} {Ω : Type u} [Field Ω]
    (s : Y ⟶ Y) (x : Spec (.of Ω) ⟶ Y) (hx : x ≫ s = x)
    (p : Y ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [IsSeparated p]
    (hp : s ≫ p = p) :
    ∃ (E : Type u) (_ : Field E) (_ : Finite E) (y : Spec (.of E) ⟶ Y), y ≫ s = y := by
  let g : Over.mk p ⟶ Over.mk p := Over.homMk s hp
  let r := 𝟙 (Over.mk p)
  let u : Over.mk (x ≫ p) ⟶ Over.mk p := Over.homMk x
  have hu : u ≫ g = u ≫ r := Over.OverMorphism.ext (hx.trans (Category.comp_id x).symm)
  let Z := (equalizer g r).left
  let i : Z ⟶ Y := (equalizer.ι g r).left
  have : Nonempty Z := ⟨(equalizer.lift u hu).left (IsLocalRing.closedPoint Ω)⟩
  have hi : i ≫ s = i :=
    (show i ≫ s = i ≫ 𝟙 Y from congrArg (fun f ↦ f.left) (equalizer.condition g r)).trans
      (Category.comp_id i)
  have : IsSeparated (Over.mk p).hom := ‹IsSeparated p›
  have : IsClosedImmersion i := inferInstanceAs (IsClosedImmersion (equalizer.ι g r).left)
  have := (i ≫ p).arithmetic_jacobson
  obtain ⟨z, _, hz⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := Z))
    isClosed_univ.isLocallyClosed
  exact ⟨Z.residueField z, inferInstance, (i ≫ p).arithmetic_finite_residueField ⟨z, hz⟩,
    Z.fromSpecResidueField z ≫ i, by rw [Category.assoc, hi]⟩

end AlgebraicGeometry
