/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceNormalPrecision
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePointedFamilies

import Nyll.SchemeTheory.Nisnevich.MilnorSupportFieldLifts
import Nyll.SchemeTheory.Nisnevich.PunctureCohomology

/-! # Approximation modulo relations on a normal pointed chart

Saturate the support of the input by taking all branches above its image.
On this finite set, choose a common precision for the single-branch
relations. A single fraction from downstairs approximates all the
prescribed values at once. Outside the image use the identity.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Order Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture.Branch

open RingMilnor RingMilnor.Surface MilnorSupport

attribute [local instance] IsNormal.stalk_normal

variable {X Y : Scheme.{u}} (f : Y ⟶ X) [Etale f] {y : Y} (I : X.IdealSheafData)
    [IsNormal Y] [IsNoetherian Y]
    (e : PointExcision f (f y) y) (hd : coheight y = 2)

local notation "J" => IdealSheafData.stalkIdeal (I.comap f) y

include e hd in
theorem exists_pullTerms_of_normal (z : BranchTerms (J)) :
    ∃ b : BranchTerms (I.stalkIdeal (f y)), ∀ (q : Branch y) (h : q.val ∉ (I.comap f).support),
      let p : InteriorPrime (J) := ⟨q.prime, (q.mem_support_iff _).not.mp h⟩
      putBranch (J) p (q.unitOfPrime q.prime q.point_prime
        (pullUnit f q rfl (term I b (map f q) (map_notMem f I q h))) - z p) ∈
          branchRelations (J) := by
  classical
  let S := map f '' {q : Branch y | ∃ h, term (I.comap f) z q h ≠ 0}
  have hS : S.Finite := (finite_terms (I.comap f) z).image (map f)
  let T := map f ⁻¹' S
  have hT : T.Finite := Set.Finite.of_finite_fibers (map f)
    (hS.subset (Set.image_preimage_subset _ _))
    (fun p _ => (finite_map f p).subset Set.inter_subset_right)
  let : Finite T := hT.to_subtype
  have hI (p : Branch (f y)) (hp : p ∈ S) : p.val ∉ I.support := by
    obtain ⟨q, ⟨h, _⟩, rfl⟩ := hp
    exact map_notMem f I q h
  let g (q : T) : InteriorPrime (J) :=
    ⟨q.val.prime, not_le_prime_of_map_eq f I _ (hI _ q.property) q.val rfl⟩
  have hg : Function.Injective (fun q : T => (g q).val) :=
    fun _ _ h => Subtype.ext (prime_injective h)
  obtain ⟨n, hn, hk⟩ := exists_relation_depth (J) (dim_two_iff.mpr hd) g
  have hs := (residue_bijective_of_unique f e.over e.unique).surjective
  obtain ⟨a, b, h⟩ := exists_pointed_fractions (f.stalkMap y).hom
    (map_maximalIdeal_of_etale f y) hs (dim_two_iff.mpr hd) _ _ hn hg (fun q => z (g q))
  have hab (p : Branch (f y)) (hp : p ∈ S) :
      a ∉ p.prime.val.asIdeal ∧ b ∉ p.prime.val.asIdeal := by
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨ha, hb, _⟩ := h ⟨q, ⟨q, hq, rfl⟩⟩
    exact ⟨(notMem_prime_stalkMap_iff f q a).mp ha, (notMem_prime_stalkMap_iff f q b).mp hb⟩
  let c (p : Branch (f y)) (_ : p.val ∉ I.support) :=
    if hp : p ∈ S then p.germSymbol a (hab p hp).1 - p.germSymbol b (hab p hp).2 else 0
  have hc : Set.Finite {p : Branch (f y) | ∃ h, c p h ≠ 0} := by
    apply hS.subset
    rintro p ⟨hp, he⟩
    by_contra h
    exact he (dite_eq_right h)
  obtain ⟨w, hw⟩ := exists_terms I c hc
  refine ⟨w, fun q hq => ?_⟩
  dsimp only
  rw [hw]
  by_cases hq' : map f q ∈ S
  · obtain ⟨ha, hb, he⟩ := h ⟨q, hq'⟩
    rw [show c (map f q) (map_notMem f I q hq) = _ from dite_eq_left hq',
      map_sub (pullUnit f q rfl), pullUnit_germSymbol f q rfl a _ ha,
      pullUnit_germSymbol f q rfl b _ hb, map_sub (q.unitOfPrime q.prime q.point_prime),
      unitOfPrime_germSymbol, unitOfPrime_germSymbol]
    exact hk ⟨q, hq'⟩ _ he
  · have hz : term (I.comap f) z q hq = 0 := by
      by_contra hn
      exact hq' ⟨q, ⟨hq, hn⟩, rfl⟩
    have he := congrArg (q.unitOfPrime q.prime q.point_prime) hz
    rw [term, AddEquiv.apply_symm_apply, map_zero] at he
    rw [show c (map f q) (map_notMem f I q hq) = 0 from dite_eq_right hq',
      map_zero, map_zero, he, sub_zero, map_zero]
    exact AddSubgroup.zero_mem _

end AlgebraicGeometry.Scheme.Nisnevich.Puncture.Branch
