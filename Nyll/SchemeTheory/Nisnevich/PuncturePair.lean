/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureBranches
public import Nyll.SchemeTheory.Nisnevich.PunctureGerm

/-! # Pairs of opens in a punctured neighbourhood

The first open varies over neighbourhoods of a fixed point. Inside its
puncture the second varies over neighbourhoods of the generic point.
Both shrink under the order. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

variable [IsIntegral X]

/-- An open neighbourhood and a dense open in its puncture. -/
structure Pair (x : X) where
  /-- Neighbourhood of the chosen point. -/
  upper : X.Opens
  /-- Smaller open on which a representative is trivialized. -/
  lower : X.Opens
  /-- The chosen point is in the larger open. -/
  mem : x ∈ upper
  /-- The smaller open is dense. -/
  generic : genericPoint X ∈ lower
  /-- The smaller open lies in the puncture. -/
  le : lower ≤ upper ⊓ awayPoint x

namespace Pair

instance pair_preorder : Preorder (Pair x) where
  le P Q := Q.upper ≤ P.upper ∧ Q.lower ≤ P.lower
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1, k.2.trans h.2⟩

instance pair_directed : IsDirectedOrder (Pair x) := by
  refine ⟨fun P Q => ?_⟩
  let M : Pair x := ⟨P.upper ⊓ Q.upper, P.lower ⊓ Q.lower, ⟨P.mem, Q.mem⟩,
    ⟨P.generic, Q.generic⟩, fun _ h => ⟨⟨(P.le h.1).1, (Q.le h.2).1⟩, (P.le h.1).2⟩⟩
  exact ⟨M, ⟨inf_le_left, inf_le_left⟩, ⟨inf_le_right, inf_le_right⟩⟩

variable {P Q T : Pair x}

theorem punctured_le (i : P ≤ Q) : Q.upper ⊓ awayPoint x ≤ P.upper ⊓ awayPoint x :=
  inf_le_inf_right (awayPoint x) i.1

/-- Restrict the ambient neighbourhood while keeping the same support there. -/
def shrink (P : Pair x) (h : x ∈ V) : Pair x where
  upper := V
  lower := V ⊓ P.lower
  mem := h
  generic := ⟨(genericPoint_specializes x).mem_open V.isOpen h, P.generic⟩
  le := fun _ hz => ⟨hz.1, (P.le hz.2).2⟩

theorem le_shrink (h : x ∈ V) (i : V ≤ P.upper) : P ≤ P.shrink h := ⟨i, inf_le_right⟩

variable (hd : coheight x = 2)

include hd in
/-- The pair with support in a finite union of prime divisors. -/
def finite (h : x ∈ U) (S : Finset (Branch x)) : Pair x where
  upper := U
  lower := (U ⊓ awayPoint x) ⊓ away S
  mem := h
  generic := ⟨generic_mem hd h, generic_mem_away S⟩
  le := inf_le_left

include hd in
/-- The pair with support in one divisor. -/
def single (h : x ∈ U) (p : Branch x) : Pair x where
  upper := U
  lower := (U ⊓ awayPoint x) ⊓ awayPoint p.val
  mem := h
  generic := ⟨generic_mem hd h,
    generic_away_of_positive (by rw [p.property.2]; exact zero_lt_one)⟩
  le := inf_le_left

include hd in
theorem exists_finite [NoetherianSpace X] (P : Pair x) :
    ∃ (S : Finset (Branch x)) (U : X.Opens) (h : x ∈ U), P ≤ finite hd h S := by
  obtain ⟨S, V, hv, he⟩ := exists_finite_branches hd P.lower P.generic
  refine ⟨S, P.upper ⊓ V, ⟨P.mem, hv⟩, inf_le_left, ?_⟩
  exact (inf_le_inf_right _ (inf_le_inf_right _ (inf_le_right : P.upper ⊓ V ≤ V))).trans he

end Pair

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
