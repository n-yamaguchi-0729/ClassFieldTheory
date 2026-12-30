/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureGeometry

/-! # Finite support by divisors in a punctured neighbourhood -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}

/-- The common complement of finitely many prime divisors through a point. -/
def away (S : Finset (Branch x)) : X.Opens := S.inf fun p => awayPoint p.val

theorem mem_away (S : Finset (Branch x)) (z : X) :
    z ∈ away S ↔ ∀ p ∈ S, ¬ p.val ⤳ z := by
  rw [away, ← SetLike.mem_coe, Opens.coe_finset_inf, Finset.inf_set_eq_iInter, Set.mem_iInter₂]
  exact forall_congr' fun p => forall_congr' fun _ => mem_awayPoint p.val z

theorem away_empty : away (∅ : Finset (Branch x)) = ⊤ := Finset.inf_empty

theorem away_insert [DecidableEq (Branch x)] (p : Branch x) (S : Finset (Branch x)) :
    away (insert p S) = awayPoint p.val ⊓ away S := Finset.inf_insert

theorem away_singleton (p : Branch x) : away {p} = awayPoint p.val := Finset.inf_singleton

theorem branch_mem_away (p : Branch x) (S : Finset (Branch x)) :
    p.val ∈ away S ↔ p ∉ S := by
  rw [mem_away]
  exact ⟨fun h hp => h p hp (specializes_refl _),
    fun hp q hq h => hp (Branch.eq_of_specializes h ▸ hq)⟩

variable [IsIntegral X]

theorem generic_mem_away (S : Finset (Branch x)) : genericPoint X ∈ away S := by
  rw [mem_away]
  intro p _
  exact (mem_awayPoint _ _).mp (generic_away_of_positive (x := p.val)
    (by rw [p.property.2]; exact zero_lt_one))

variable [NoetherianSpace X] (hd : coheight x = 2)

include hd in
/-- Any closed set missing the generic point is covered, near the puncture,
by finitely many prime divisors through `x`. -/
theorem exists_finite_branches (D : X.Opens) (h : genericPoint X ∈ D) :
    ∃ (S : Finset (Branch x)) (U : X.Opens), x ∈ U ∧
      (U ⊓ awayPoint x) ⊓ away S ≤ D := by
  classical
  obtain ⟨T, he, ht⟩ := exists_awaySet D
  let A := {p : Branch x | p.val ∈ T}
  have hf : A.Finite := T.finite_toSet.preimage (Subtype.val_injective.injOn)
  let V := T.filter fun y => ¬ y ⤳ x
  have hx : x ∈ awaySet V := (mem_awaySet _ _).mpr fun y hy => (Finset.mem_filter.mp hy).2
  refine ⟨hf.toFinset, awaySet V, hx, ?_⟩
  intro z hz
  rw [← he, mem_awaySet]
  intro y hy hyz
  have hyx : y ⤳ x := by
    by_contra e
    exact (mem_awaySet V z).mp hz.1.1 y (Finset.mem_filter.mpr ⟨hy, e⟩) hyz
  have hya : y ∈ awayPoint x := hyz.mem_open (awayPoint x).isOpen hz.1.2
  have hn : y ≠ genericPoint X := fun e => ht y hy (e.symm ▸ h)
  let p : Branch x := ⟨y, hyx, coheight_of_strict hd hyx hya hn⟩
  exact (mem_away _ _).mp hz.2 p (hf.mem_toFinset.mpr hy) hyz

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
