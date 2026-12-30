/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauStratum

/-! # Supports between consecutive codimensions in a local scheme -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}

/-- Remove the closures of a finite set of points in one local stratum. -/
def outside (S : Finset (Stratum x r)) : X.Opens :=
  awaySet (S.map ⟨Subtype.val, Subtype.val_injective⟩)

theorem mem_outside (S : Finset (Stratum x r)) (z : X) :
    z ∈ outside S ↔ ∀ p ∈ S, ¬ p.val ⤳ z := by
  rw [outside, mem_awaySet]
  exact ⟨fun h p hp => h p.val (Finset.mem_map.mpr ⟨p, hp, rfl⟩), fun h _ hx => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hx
    exact h p hp⟩

theorem outside_empty : outside (∅ : Finset (Stratum x r)) = ⊤ := by
  rw [outside, Finset.map_empty, awaySet_empty]

open Classical in
theorem outside_insert (p : Stratum x r) (S : Finset (Stratum x r)) :
    outside (insert p S) = awayPoint p.val ⊓ outside S := by
  rw [outside, Finset.map_insert, awaySet_insert]
  rfl

theorem below_outside (S : Finset (Stratum x r)) : Below x r (outside S) := by
  intro y hy hc
  rw [mem_outside]
  exact fun p _ => (mem_awayPoint _ _).mp (p.away y hy hc)

theorem separated (p : Stratum x r) (S : Finset (Stratum x r)) (hp : p ∉ S) :
    Below x (r + 1) (outside S ⊔ awayPoint p.val) := by
  apply p.near
  exact (mem_outside _ _).mpr fun q hq e => hp (q.eq_of_specializes e ▸ hq)

/-- A pair of open neighbourhoods of consecutive steps of the codimension filtration. -/
structure Pair (x : X) (r : ℕ) where
  /-- Contains the generizations in codimension at most `r`. -/
  upper : X.Opens
  /-- Contains the generizations in codimension less than `r`. -/
  lower : X.Opens
  /-- The larger neighbourhood contains the required locus. -/
  cover : Below x (r + 1) upper
  /-- The smaller neighbourhood contains the preceding locus. -/
  small : Below x r lower
  /-- The neighbourhoods are nested. -/
  le : lower ≤ upper

namespace Pair

instance : Preorder (Pair x r) where
  le P Q := Q.upper ≤ P.upper ∧ Q.lower ≤ P.lower
  le_refl _ := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h k := ⟨k.1.trans h.1, k.2.trans h.2⟩

instance : IsDirectedOrder (Pair x r) where
  directed P Q := ⟨⟨P.upper ⊓ Q.upper, P.lower ⊓ Q.lower, P.cover.inf Q.cover,
    P.small.inf Q.small, inf_le_inf P.le Q.le⟩, ⟨inf_le_left, inf_le_left⟩,
    ⟨inf_le_right, inf_le_right⟩⟩

/-- Removing a finite collection of point closures from an open. -/
def finite (h : Below x (r + 1) U) (S : Finset (Stratum x r)) : Pair x r :=
  ⟨U, U ⊓ outside S, h, h.weaken.inf (below_outside S), inf_le_left⟩

/-- Removing the closure of a single point from an open. -/
def single (h : Below x (r + 1) U) (p : Stratum x r) : Pair x r :=
  ⟨U, U ⊓ awayPoint p.val, h, h.weaken.inf p.away, inf_le_left⟩

/-- A pair in the next codimension, used to define the differential. -/
def nextPair (P : Pair x r) : Pair x (r + 1) :=
  ⟨⊤, P.upper, Below.top _ _, P.cover, le_top⟩

theorem nextPair_mono {P Q : Pair x r} (i : P ≤ Q) : P.nextPair ≤ Q.nextPair :=
  ⟨le_rfl, i.1⟩

theorem exists_finite [NoetherianSpace X] (P : Pair x r) :
    ∃ (S : Finset (Stratum x r)) (V : X.Opens) (h : Below x (r + 1) V), P ≤ finite h S := by
  classical
  obtain ⟨T, he, ht⟩ := exists_awaySet P.lower
  let A := {p : Stratum x r | p.val ∈ T}
  have hf : A.Finite := T.finite_toSet.preimage Subtype.val_injective.injOn
  let D := T.filter fun z => ¬ (z ⤳ x ∧ coheight z ≤ r)
  have hD : Below x (r + 1) (awaySet D) := by
    intro y hy hc
    rw [Nat.cast_succ, ENat.lt_add_one_iff (ENat.natCast_ne_top r)] at hc
    exact (mem_awaySet _ _).mpr fun z hz h => (Finset.mem_filter.mp hz).2
      ⟨h.trans hy, (coheight_anti (show y ≤ z from h)).trans hc⟩
  refine ⟨hf.toFinset, P.upper ⊓ awaySet D, P.cover.inf hD, inf_le_left, ?_⟩
  intro y hy
  rw [← he, mem_awaySet]
  intro z hz h
  have hm : z ⤳ x ∧ coheight z ≤ r := by
    by_contra hn
    exact (mem_awaySet D y).mp hy.1.2 z (Finset.mem_filter.mpr ⟨hz, hn⟩) h
  have h' : r ≤ coheight z := le_of_not_gt fun hc => ht _ hz (P.small _ hm.1 hc)
  let p : Stratum x r := ⟨z, hm.1, hm.2.antisymm h'⟩
  exact (mem_outside _ _).mp hy.2 p (hf.mem_toFinset.mpr hz) h

end Pair

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
