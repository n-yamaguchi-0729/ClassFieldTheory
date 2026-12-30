/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ClosedCurve
public import Nyll.SchemeTheory.LocalGeometry.CurveChain
public import Nyll.SchemeTheory.Cycles.Zero.Pushforward
import StacksFrontier.AlgebraicGeometry.Limits.ReducedInducedSubscheme

/-! # Connecting closed points by the curves in the class group -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
  [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

/-- The reduced structure on a given one-dimensional irreducible
closed set gives an index for the class group, with normalized branches
above every original closed point on it. -/
theorem exists_closedCurve_lifts (Z : IrreducibleCloseds X)
    (hd : topologicalKrullDim (Z : Set X) = 1) :
    let := LocallyOfFiniteType.jacobsonSpace p
    ∃ C : ClosedCurve p, ∀ x : closedPoints X, x.val ∈ Z →
      ∃ y : closedPoints C.normalized, C.inclusion.onClosedPoints y = x := by
  intro jac
  let V := Scheme.IdealSheafData.vanishingIdeal (⟨Z, Z.isClosed⟩ : Closeds X)
  have : IsIntegral V.subscheme :=
    (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
      ⟨Subtype.irreducibleSpace Z.isIrreducible,
        Scheme.IdealSheafData.isReduced_subscheme_vanishingIdeal _⟩
  have hc : IsCurve k (V.subschemeι ≫ p) :=
    { toIsIntegral := inferInstance, topologicalKrullDim_eq_one := hd }
  let C : ClosedCurve p := ⟨V, hc⟩
  refine ⟨C, fun x hx ↦ ?_⟩
  let t : V.subscheme := ⟨x.val, hx⟩
  obtain ⟨b, hb⟩ := C.normalize.surjective t
  have hb' : C.inclusion b = x.val := by
    rw [ClosedCurve.inclusion, Scheme.Hom.comp_apply, hb]
    rfl
  have := LocallyOfFiniteType.jacobsonSpace C.base
  have hz : IsClosed ({x.val} : Set X) := x.property
  obtain ⟨w, hw, hc⟩ := nonempty_inter_closedPoints (Z := C.inclusion ⁻¹' {x.val})
    ⟨b, hb'⟩ (hz.preimage C.inclusion.continuous).isLocallyClosed
  exact ⟨⟨w, hc⟩, Subtype.ext hw⟩

/-- Kerz–Schmidt 1.2 in the geometric case, keeping the two branches of
each link and allowing the two residue extensions to be different. -/
theorem closedCurve_chain [PreconnectedSpace X] (x y : closedPoints X) :
    let := LocallyOfFiniteType.jacobsonSpace p
    Relation.EqvGen (fun a b : closedPoints X ↦
      ∃ (C : ClosedCurve p) (u v : closedPoints C.normalized),
        C.inclusion.onClosedPoints u = a ∧ C.inclusion.onClosedPoints v = b) x y := by
  intro jac
  induction eqvGen_closedPoints_curve p x y with
  | rel a b h =>
    obtain ⟨Z, hd, ha, hb⟩ := h
    obtain ⟨C, hl⟩ := exists_closedCurve_lifts p Z hd
    obtain ⟨u, hu⟩ := hl a ha
    obtain ⟨v, hv⟩ := hl b hb
    exact .rel a b ⟨C, u, v, hu, hv⟩
  | refl a => exact .refl a
  | symm a b _ h => exact .symm a b h
  | trans a b c _ _ h₁ h₂ => exact .trans a b c h₁ h₂

end HigherDimensionalClassFieldTheory.Wiesend
