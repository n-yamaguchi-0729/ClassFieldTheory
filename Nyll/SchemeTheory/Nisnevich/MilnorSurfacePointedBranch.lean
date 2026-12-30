/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePointedGerm
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePointedApproximation
public import Nyll.SchemeTheory.Nisnevich.PointExcision
public import Nyll.SchemeTheory.Nisnevich.PunctureInterior

import Nyll.SchemeTheory.Nisnevich.MilnorSupportFieldLifts
import Nyll.SchemeTheory.Nisnevich.PunctureCohomology

/-! # Simultaneous approximation above a branch in a Nisnevich chart

A point of codimension two and a pointed étale chart over it have identical
finite jets. Consequently every tuple of branch functions over an interior
branch is, up to the induced branch congruences, the pullback of one function
on the original branch. The branches need not be normal.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Order Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture.Branch

open RingMilnor RingMilnor.Surface MilnorSupport

variable {X Y : Scheme.{u}} {x : X}

theorem prime_injective : Function.Injective (prime (x := x)) :=
  (heightOnePrimeEquivCoheightOneGenerization x).symm.injective

variable (f : Y ⟶ X) [Etale f] {y : Y} (I : X.IdealSheafData) (p : Branch (f y))

theorem not_le_prime_of_map_eq (hp : p.val ∉ I.support) (q : Branch y) (h : map f q = p) :
    ¬ (I.comap f).stalkIdeal y ≤ q.prime.val.asIdeal := by
  subst p
  rw [← Branch.mem_support_iff, IdealSheafData.support_comap]
  exact hp

variable [IsNoetherian Y] (e : PointExcision f (f y) y) (hd : coheight y = 2)

include e hd in
private theorem exists_pointed_data (hp : p.val ∉ I.support)
    (z : ∀ q : Branch y, K (Y.residueField q.val) 1) :
    ∃ a b : X.presheaf.stalk (f y), ∀ q : Branch y, map f q = p →
      ∃ (ha : f.stalkMap y a ∉ q.prime.val.asIdeal) (hb : f.stalkMap y b ∉ q.prime.val.asIdeal),
        Surface.germ q.prime (f.stalkMap y a) ha - Surface.germ q.prime (f.stalkMap y b) hb -
          q.unitOfPrime q.prime q.point_prime (z q) ∈
            branchPrincipal ((I.comap f).stalkIdeal y) q.prime := by
  let T := {q : Branch y // map f q = p}
  let : Finite T := (finite_map f p).to_subtype
  let g (q : T) := q.val.prime
  have hg : Function.Injective g := fun _ _ h => Subtype.ext (prime_injective h)
  have hJ (q : T) := not_le_prime_of_map_eq f I p hp q.val q.property
  have hs := (residue_bijective_of_unique f e.over e.unique).surjective
  obtain ⟨a, b, h⟩ := exists_pointed_fractions (f.stalkMap y).hom
    (map_maximalIdeal_of_etale f y) hs (dim_two_iff.mpr hd) ((I.comap f).stalkIdeal y)
    g hJ hg (fun q => q.val.unitOfPrime q.val.prime q.val.point_prime (z q.val))
  exact ⟨a, b, fun q hq => h ⟨q, hq⟩⟩

include e hd in
/-- One rational function downstairs gives the prescribed classes on all branches above it. -/
theorem exists_pullUnit (hp : p.val ∉ I.support)
    (z : ∀ q : Branch y, K (Y.residueField q.val) 1) :
    ∃ b : K (X.residueField p.val) 1, ∀ (q : Branch y) (h : map f q = p),
      q.unitOfPrime q.prime q.point_prime (pullUnit f q h b - z q) ∈
        branchPrincipal ((I.comap f).stalkIdeal y) q.prime := by
  by_cases h : ∃ q : Branch y, map f q = p
  · obtain ⟨r, rfl⟩ := h
    obtain ⟨a, b, hab⟩ := exists_pointed_data f I _ e hd hp z
    obtain ⟨ha, hb, _⟩ := hab r rfl
    refine ⟨(map f r).germSymbol a ((notMem_prime_stalkMap_iff f r a).mp ha) -
      (map f r).germSymbol b ((notMem_prime_stalkMap_iff f r b).mp hb), fun q hq => ?_⟩
    obtain ⟨ha', hb', he⟩ := hab q hq
    rw [map_sub (pullUnit f q hq), pullUnit_germSymbol f q hq a _ ha',
      pullUnit_germSymbol f q hq b _ hb', map_sub, map_sub, unitOfPrime_germSymbol,
      unitOfPrime_germSymbol]
    exact he
  · exact ⟨0, fun q hq => (h ⟨q, hq⟩).elim⟩

end AlgebraicGeometry.Scheme.Nisnevich.Puncture.Branch
