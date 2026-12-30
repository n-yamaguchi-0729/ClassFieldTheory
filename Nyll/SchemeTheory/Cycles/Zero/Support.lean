/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.Pushforward
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.ResidueTrdeg

/-! # Pushforward and the support of a zero-cycle -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.ZeroCycle

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [JacobsonSpace X]

/-- Restricting the pushforward to any collection of closed points is the
same as restricting the cycle to their inverse image before pushing. -/
theorem push_filter [LocallyOfFiniteType f] (P : closedPoints X → Prop) [DecidablePred P]
    [DecidablePred (fun y ↦ P (f.onClosedPoints y))] (b : ZeroCycle Y) :
    push f (b.filter fun y ↦ P (f.onClosedPoints y)) = (push f b).filter P := by
  let Q (y : closedPoints Y) := P (f.onClosedPoints y)
  let r : ZeroCycle Y →+ ZeroCycle Y := Finsupp.filterAddHom Q
  let s : ZeroCycle X →+ ZeroCycle X := Finsupp.filterAddHom P
  have h : (push f).comp r = s.comp (push f) := by
    apply hom_ext
    intro y
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, push_point, map_nsmul]
    by_cases hy : P (f.onClosedPoints y)
    · have hr : r (point y) = point y := Finsupp.filter_single_of_pos Q hy
      have hs : s (point (f.onClosedPoints y)) = point (f.onClosedPoints y) :=
        Finsupp.filter_single_of_pos P hy
      rw [hr, hs, push_point]
    · have hr : r (point y) = 0 := Finsupp.filter_single_of_neg Q hy
      have hs : s (point (f.onClosedPoints y)) = 0 := Finsupp.filter_single_of_neg P hy
      rw [hr, hs, map_zero, smul_zero]
  exact DFunLike.congr_fun h b

/-- A cycle can be restricted to the fibres over the support of its own
pushforward without changing that pushforward. This removes fibres where
positive and negative coefficients cancel. -/
theorem exists_push_eq_with_support [LocallyOfFiniteType f] (b : ZeroCycle Y) :
    ∃ c : ZeroCycle Y, push f c = push f b ∧
      ∀ y ∈ c.support, f.onClosedPoints y ∈ (push f b).support := by
  classical
  let P (x : closedPoints X) := x ∈ (push f b).support
  refine ⟨b.filter (fun y ↦ P (f.onClosedPoints y)), ?_, ?_⟩
  · rw [push_filter f P]
    exact (Finsupp.filter_eq_self_iff _ _).mpr fun _ hx ↦ Finsupp.mem_support_iff.mpr hx
  · intro y hy
    rw [Finsupp.support_filter, Finset.mem_filter] at hy
    exact hy.2

/-- Every closed point on the image of a closed immersion lifts with
multiplicity one. -/
theorem exists_push_point_of_mem_range [IsClosedImmersion f]
    (x : closedPoints X) (hx : x.val ∈ Set.range f) :
    ∃ y : closedPoints Y, push f (point y) = point x := by
  obtain ⟨z, hz⟩ := hx
  have he : f ⁻¹' {x.val} = ({z} : Set Y) := by
    ext w
    change f w = x.val ↔ w = z
    rw [← hz, f.isClosedEmbedding.injective.eq_iff]
  have hc : IsClosed ({z} : Set Y) := he ▸ x.property.preimage f.continuous
  let y : closedPoints Y := ⟨z, hc⟩
  have hy : f.onClosedPoints y = x := Subtype.ext hz
  exact ⟨y, by
    rw [push_point, Stacks.Chow.residueDegree_eq_one_of_isPreimmersion, one_smul, hy]⟩

/-- A closed subscheme carries every zero-cycle supported on its image,
including cycles with negative coefficients. -/
theorem exists_push_of_support_subset_range [IsClosedImmersion f]
    (a : ZeroCycle X) (ha : ∀ x ∈ a.support, x.val ∈ Set.range f) :
    ∃ b : ZeroCycle Y, push f b = a := by
  have he : (∑ x ∈ a.support, a x • point x) = a := by
    have hi : lift point = AddMonoidHom.id (ZeroCycle X) :=
      hom_ext fun x ↦ lift_point point x
    exact (lift_apply point a).symm.trans (DFunLike.congr_fun hi a)
  change a ∈ (push f).range
  rw [← he]
  apply AddSubgroup.sum_mem
  intro x hx
  obtain ⟨y, hy⟩ := exists_push_point_of_mem_range f x (ha x hx)
  have hx' : point x ∈ (push f).range := ⟨point y, hy⟩
  exact (push f).range.zsmul_mem hx' (a x)

end AlgebraicGeometry.ZeroCycle
