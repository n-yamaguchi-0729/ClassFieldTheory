/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PointDimension

/-! # Removing finitely many closed points

On the last two levels of the dimension filtration, a closed support
is a finite union of point closures. Two distinct one-dimensional
closures can meet only in a finite closed set. -/

@[expose] public section

noncomputable section

universe u

open TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

variable {X : Scheme.{u}}

/-- The open complement of a point closure. -/
def awayPoint (x : X) : X.Opens := ⟨(closure {x})ᶜ, isClosed_closure.isOpen_compl⟩

/-- The common complement of finitely many point closures. -/
def awaySet (S : Finset X) : X.Opens := S.inf awayPoint

/-- The complement of a finite set of closed points. -/
def punctured (S : Finset (closedPoints X)) : X.Opens := S.inf fun x => awayPoint x.val

theorem mem_awayPoint (x z : X) : z ∈ awayPoint x ↔ ¬ x ⤳ z :=
  not_congr specializes_iff_mem_closure.symm

theorem mem_awaySet (S : Finset X) (z : X) : z ∈ awaySet S ↔ ∀ x ∈ S, ¬ x ⤳ z := by
  rw [awaySet, ← SetLike.mem_coe, Opens.coe_finset_inf, Finset.inf_set_eq_iInter, Set.mem_iInter₂]
  exact forall_congr' fun x => forall_congr' fun _ => mem_awayPoint x z

theorem mem_punctured (S : Finset (closedPoints X)) (z : X) :
    z ∈ punctured S ↔ ∀ x ∈ S, x.val ≠ z := by
  rw [punctured, ← SetLike.mem_coe, Opens.coe_finset_inf, Finset.inf_set_eq_iInter, Set.mem_iInter₂]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  change z ∈ (closure {x.val})ᶜ ↔ _
  rw [(mem_closedPoints_iff.mp x.property).closure_eq]
  exact not_congr eq_comm

theorem closedPoint_mem_punctured (S : Finset (closedPoints X)) (x : closedPoints X) :
    x.val ∈ punctured S ↔ x ∉ S := by
  rw [mem_punctured]
  exact ⟨fun h hx => h x hx rfl, fun h y hy he => h (Subtype.ext he ▸ hy)⟩

theorem punctured_antitone {S T : Finset (closedPoints X)} (h : S ⊆ T) :
    punctured T ≤ punctured S := by
  intro z hz
  exact (mem_punctured _ _).mpr fun x hx => (mem_punctured _ _).mp hz x (h hx)

theorem punctured_empty : punctured (∅ : Finset (closedPoints X)) = ⊤ :=
  Finset.inf_empty

theorem punctured_singleton (x : closedPoints X) : punctured {x} = awayPoint x.val :=
  Finset.inf_singleton

theorem punctured_insert [DecidableEq (closedPoints X)]
    (x : closedPoints X) (S : Finset (closedPoints X)) :
    punctured (insert x S) = punctured {x} ⊓ punctured S := by
  rw [punctured_singleton, punctured, Finset.inf_insert]
  rfl

theorem punctured_sup {x : closedPoints X} {S : Finset (closedPoints X)} (h : x ∉ S) :
    ⊤ ≤ punctured {x} ⊔ punctured S := by
  intro z _
  by_cases hx : x.val = z
  · subst z
    exact Or.inr ((closedPoint_mem_punctured S x).mpr h)
  exact Or.inl ((mem_punctured _ _).mpr fun y hy => Finset.mem_singleton.mp hy ▸ hx)

theorem awaySet_insert [DecidableEq X] (x : X) (S : Finset X) :
    awaySet (insert x S) = awayPoint x ⊓ awaySet S := by
  rw [awaySet, Finset.inf_insert]
  rfl

theorem awaySet_empty : awaySet (∅ : Finset X) = ⊤ := Finset.inf_empty

variable [NoetherianSpace X]

theorem exists_awaySet (U : X.Opens) :
    ∃ S : Finset X, awaySet S = U ∧ ∀ x ∈ S, x ∉ U := by
  obtain ⟨S, hs, hS, hg⟩ := finite_generators_of_closed U.isOpen.isClosed_compl
  refine ⟨hs.toFinset, ?_, fun x hx => hS (hs.mem_toFinset.mp hx)⟩
  apply SetLike.ext
  intro z
  rw [mem_awaySet]
  refine ⟨fun h => ?_, fun hz x hx he => hS (hs.mem_toFinset.mp hx) (he.mem_open U.isOpen hz)⟩
  by_contra hz
  obtain ⟨x, hx, he⟩ := hg z hz
  exact h x (hs.mem_toFinset.mpr hx) he

theorem exists_punctured (U : X.Opens) (h : ∀ x : X, x ∉ U → IsClosed ({x} : Set X)) :
    ∃ S : Finset (closedPoints X), punctured S = U := by
  obtain ⟨S, he, hs⟩ := exists_awaySet U
  let f (x : S) : closedPoints X := ⟨x.val, h _ (hs _ x.property)⟩
  let A := Set.finite_range f
  refine ⟨A.toFinset, ?_⟩
  apply SetLike.ext
  intro z
  rw [mem_punctured, ← he, mem_awaySet]
  constructor
  · intro hz x hx hxz
    have hz' : z = x := (h x (hs x hx)).closure_subset hxz.mem_closure
    exact hz (f ⟨x, hx⟩) (A.mem_toFinset.mpr ⟨_, rfl⟩) hz'.symm
  intro hz y hy
  obtain ⟨x, rfl⟩ := A.mem_toFinset.mp hy
  exact fun he' => hz _ x.property (he' ▸ specializes_refl _)

/-- After removing finitely many closed points, one point closure of
dimension at most one is disjoint from all the others. -/
theorem exists_punctured_disjoint {x : X} {S : Finset X} (hx : x ∉ S)
    (hd : height x ≤ 1) (hs : ∀ y ∈ S, height y ≤ 1) :
    ∃ T : Finset (closedPoints X), punctured T = awayPoint x ⊔ awaySet S := by
  apply exists_punctured
  intro z hz
  have h₁ : x ⤳ z := by
    by_contra h
    exact hz (Or.inl ((mem_awayPoint x z).mpr h))
  by_cases he : x = z
  · subst z
    have hn : ¬ ∀ y ∈ S, ¬ y ⤳ x := fun h => hz (Or.inr ((mem_awaySet S x).mpr h))
    push Not at hn
    obtain ⟨y, hy, hyx⟩ := hn
    exact isClosed_of_strict_specialization (hs y hy) hyx (fun e => hx (e ▸ hy))
  exact isClosed_of_strict_specialization hd h₁ he

end AlgebraicGeometry.Scheme.Nisnevich
