/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePointedTerms

/-! # Approximating a finitely supported family of interior branch functions

The downstairs family can be chosen with support contained in the image of
the original support. On a branch in this image use simultaneous approximation
on its entire fibre, including coordinates that were originally zero. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture.Branch

open RingMilnor RingMilnor.Surface

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [Etale f] {y : Y} (I : X.IdealSheafData)

theorem map_notMem (q : Branch y) (h : q.val ∉ (I.comap f).support) :
    (map f q).val ∉ I.support := by
  rw [IdealSheafData.support_comap] at h
  exact h

variable [IsNoetherian Y] (e : PointExcision f (f y) y) (hd : coheight y = 2)

local notation "J" => IdealSheafData.stalkIdeal (I.comap f) y

include e hd in
theorem exists_pullTerms (z : BranchTerms (J)) :
    ∃ b : BranchTerms (I.stalkIdeal (f y)), ∀ (q : Branch y) (h : q.val ∉ (I.comap f).support),
      q.unitOfPrime q.prime q.point_prime
        (pullUnit f q rfl (term I b (map f q) (map_notMem f I q h))) -
        z ⟨q.prime, (q.mem_support_iff _).not.mp h⟩ ∈ branchPrincipal (J) q.prime := by
  classical
  let w (q : Branch y) := if h : q.val ∉ (I.comap f).support then term (I.comap f) z q h else 0
  choose a ha using fun (p : Branch (f y)) (h : p.val ∉ I.support) =>
    exists_pullUnit f I p e hd h w
  let S := map f '' {q : Branch y | ∃ h, term (I.comap f) z q h ≠ 0}
  have hS : S.Finite := (finite_terms (I.comap f) z).image (map f)
  let c (p : Branch (f y)) (h : p.val ∉ I.support) := if p ∈ S then a p h else 0
  have hc : Set.Finite {p : Branch (f y) | ∃ h, c p h ≠ 0} := by
    apply hS.subset
    rintro p ⟨h, hn⟩
    by_contra hp
    exact hn (ite_eq_right hp)
  obtain ⟨b, hb⟩ := exists_terms I c hc
  refine ⟨b, fun q h => ?_⟩
  rw [hb]
  by_cases hq : map f q ∈ S
  · have he := ha (map f q) (map_notMem f I q h) q rfl
    rw [map_sub, show w q = term (I.comap f) z q h from dite_eq_left h, term,
      AddEquiv.apply_symm_apply] at he
    rw [show c (map f q) (map_notMem f I q h) = a _ _ from ite_eq_left hq]
    exact he
  · have hz : term (I.comap f) z q h = 0 := by
      by_contra hn
      exact hq ⟨q, ⟨h, hn⟩, rfl⟩
    have he := congrArg (q.unitOfPrime q.prime q.point_prime) hz
    rw [term, AddEquiv.apply_symm_apply, map_zero] at he
    rw [show c (map f q) (map_notMem f I q h) = 0 from ite_eq_right hq,
      map_zero, map_zero, he, sub_zero]
    exact AddSubgroup.zero_mem _

end AlgebraicGeometry.Scheme.Nisnevich.Puncture.Branch
