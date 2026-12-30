/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureInterior
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceMoving

/-! # Simultaneous approximation at the boundary of a surface germ

The localization dictionary identifies the congruence conditions
on the function field at all boundary divisors through the point
with those on the fraction field of its local ring. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

open scoped DirectSum
open Stacks.Chow RingMilnor RingMilnor.Surface MilnorSupport

attribute [local instance] IsNormal.stalk_normal

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] (hd : coheight x = 2)
    (I : X.IdealSheafData)

local notation "M" => absolute (symbolsFunctor 2) X
local notation "N" => relative (symbolsFunctor 2) I
local notation "ι" => kernel.ι (reduce (symbolsFunctor 2) I)
local notation "η" => genericPoint X
local notation "R" => X.presheaf.stalk x
local notation "J" => I.stalkIdeal x

omit [IsNoetherian X] in
theorem mem_modulusMap_iff (a : K X.functionField 2) :
    stalkFunctionEquiv x a ∈ (modulusMap (J) 2).ker ↔
      ∀ q : Branch x, q.val ∈ I.support → a ∈ stalkCongruence I q.val 2 := by
  rw [mem_modulusMap_ker_iff]
  constructor
  · intro h q
    obtain ⟨p, rfl⟩ := (heightOnePrimeEquivCoheightOneGenerization x).surjective q
    intro hp
    exact (mem_stalkCongruence_iff I x p a).mpr (h p ((mem_support_iff I x p).mp hp))
  · intro h p hp
    exact (mem_stalkCongruence_iff I x p a).mp
      (h (heightOnePrimeEquivCoheightOneGenerization x p) ((mem_support_iff I x p).mpr hp))

theorem exists_boundary_approximation (hi : genericPoint X ∉ I.support)
    (b : ∀ q : Branch x, q.val ∈ I.support → K X.functionField 2) :
    ∃ a : K X.functionField 2, ∀ (q : Branch x) (h : q.val ∈ I.support),
      a - b q h ∈ stalkCongruence I q.val 2 := by
  let B := boundaryPrimes (J)
  have hJ := stalkIdeal_ne_bot_of_generic I hi x
  have : Finite B := (boundaryPrimes_finite (J) hJ).to_subtype
  let L : ∀ p : B, Ideal (At p.val) := fun p => (J).map (algebraMap (R) (At p.val))
  let v (p : B) := b (heightOnePrimeEquivCoheightOneGenerization x p.val)
    ((mem_support_iff I x p.val).mpr p.property)
  obtain ⟨z, hz⟩ := boundaryMap_surjective B L
    (fun p => branchLocalization_ne_bot (J) hJ p.val)
    1 (fun p => QuotientAddGroup.mk (stalkFunctionEquiv x (v p)))
  obtain ⟨a, rfl⟩ := (stalkFunctionEquiv x).surjective z
  refine ⟨a, ?_⟩
  intro q
  obtain ⟨p, rfl⟩ := (heightOnePrimeEquivCoheightOneGenerization x).surjective q
  intro hp
  apply (mem_stalkCongruence_iff I x p _).mpr
  rw [map_sub]
  exact QuotientAddGroup.eq_iff_sub_mem.mp
    (congrFun hz ⟨p, (mem_support_iff I x p).mp hp⟩)

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
