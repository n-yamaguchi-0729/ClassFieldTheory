/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRelativeValue

/-! # The vanishing criterion for the relative boundary -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support CategoryTheory.Limits

attribute [local instance] smallNisnevichGrothendieck

open RingMilnor Order

variable {X : Scheme.{u}}

variable (I : X.IdealSheafData) (U : X.Etale) [IsIntegral U.left] (x : U.left)
    [IsDiscreteValuationRing (U.left.presheaf.stalk x)] [NoetherianSpace U.left]
    (hx : x ∈ (I.comap (schemeMap U)).support) (hc : IsClosed ({x} : Set U.left)) {d : ℕ}

local notation "𝓖" => relative (symbolsFunctor d) I

include hx hc in
theorem boundary_zero_of_stalkCongruence
    (s : (𝓖).obj.obj (op (openTest U (awayPoint x))))
    (hs : modulusSymbol (I.comap (schemeMap U)) x d
      (relativeValue I U (generic_mem_awayPoint x) d s) = 0) :
    supportSectionBoundary (𝓖) (openInclusion U (awayPoint x)) s = 0 := by
  obtain ⟨a, ha', ha''⟩ := (modulusSymbol_eq_zero_iff _ _ _).mp hs
  obtain ⟨A, ha, b, s', hb, hs'⟩ := exists_relative_germ I x hx a ha'
  have hA := ((genericPoint_spec U.left).specializes trivial).mem_open A.isOpen ha
  have he : relativeValue I U (generic_mem_awayPoint x) d s = relativeValue I U hA d s' := by
    refine ha''.symm.trans ?_
    rw [← hb, germ_comp_stalk x ha hA, relativeValue, AddMonoidHom.comp_apply, hs', value_raw]
  obtain ⟨B, hB, i, j, hij⟩ := relativeValue_eq I U _ _ s s' he
  obtain ⟨E, he, hE⟩ := exists_near_puncture x B hB
  let D := E ⊓ A
  have hD : ((awayPoint x : U.left.Opens) : Set U.left)ᶜ ⊆ D := by
    intro z hz
    have hz' : x ⤳ z := not_not.mp (fun h' => hz ((mem_awayPoint x z).mpr h'))
    obtain rfl := Set.mem_singleton_iff.mp (hc.closure_subset hz'.mem_closure)
    exact ⟨he, ha⟩
  let k : D ⊓ awayPoint x ≤ B := (inf_le_inf_right _ (inf_le_left : D ≤ E)).trans hE
  let l := (inf_le_right : D ≤ A)
  let t := (𝓖).obj.map (inside (U := U) l).op s'
  apply boundary_eq_zero_of_nearby hD s t
  have h := congrArg ((𝓖).obj.map (inside (U := U) k).op) hij
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
    inside_comp, inside_comp] at h
  unfold t
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, inside_comp]
  exact h

variable [IsLocallyNoetherian X] [IsNormal X]
    (hi : genericPoint U.left ∉ (I.comap (schemeMap U)).support) (hd : 0 < d)

include hx hc hi hd in
theorem boundary_eq_zero_iff_stalkCongruence
    (s : (𝓖).obj.obj (op (openTest U (awayPoint x)))) :
    supportSectionBoundary (𝓖) (openInclusion U (awayPoint x)) s = 0 ↔
      modulusSymbol (I.comap (schemeMap U)) x d
          (relativeValue I U (generic_mem_awayPoint x) d s) = 0 := by
  refine ⟨fun h => ?_, boundary_zero_of_stalkCongruence I U x hx hc s⟩
  obtain ⟨a, rfl⟩ := (supportSectionBoundary_eq_zero_iff _ s).mp h
  exact modulusSymbol_eq_zero_of_section I U x hi hx hd _ a

include hx hc hi hd in
theorem boundary_eq_iff_modulusSymbol
    (s t : (𝓖).obj.obj (op (openTest U (awayPoint x)))) :
    supportSectionBoundary (𝓖) (openInclusion U (awayPoint x)) s =
        supportSectionBoundary (𝓖) (openInclusion U (awayPoint x)) t ↔
      modulusSymbol (I.comap (schemeMap U)) x d
          (relativeValue I U (generic_mem_awayPoint x) d s) =
        modulusSymbol (I.comap (schemeMap U)) x d
          (relativeValue I U (generic_mem_awayPoint x) d t) := by
  rw [← sub_eq_zero, ← map_sub, boundary_eq_zero_iff_stalkCongruence I U x hx hc hi hd,
    map_sub, map_sub, sub_eq_zero]

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
