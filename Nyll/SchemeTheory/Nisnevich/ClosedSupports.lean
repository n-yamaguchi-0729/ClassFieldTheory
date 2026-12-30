/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Order.Preorder.Finite
public import Mathlib.AlgebraicGeometry.Properties

/-! # Finite sets of generic points of closed supports -/

@[expose] public section

noncomputable section

universe u

open TopologicalSpace CategoryTheory

namespace AlgebraicGeometry.Scheme.Nisnevich

variable {X Y : Scheme.{u}}

/-- In a Noetherian scheme each closed support is the union of the
specializations of a finite set of points of the support. -/
theorem finite_generators_of_closed [NoetherianSpace X] {Z : Set X} (hZ : IsClosed Z) :
    ∃ S : Set X, S.Finite ∧ S ⊆ Z ∧ ∀ z ∈ Z, ∃ s ∈ S, s ⤳ z := by
  obtain ⟨C, hf, hc, hi, he⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  let g (c : C) := (hi _ c.property).genericPoint
  have : Finite C := hf
  refine ⟨Set.range g, Set.finite_range _, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩
    rw [he]
    exact Set.mem_sUnion.mpr ⟨c, c.property,
      ((hi _ c.property).isGenericPoint_genericPoint (hc _ c.property)).mem⟩
  intro z hz
  rw [he] at hz
  obtain ⟨c, hc', hzc⟩ := Set.mem_sUnion.mp hz
  exact ⟨g ⟨c, hc'⟩, ⟨_, rfl⟩, ((hi c hc').isGenericPoint_genericPoint
    (hc c hc')).specializes hzc⟩

/-- An open neighbourhood avoiding finitely many points which do not
specialize to the prescribed point. -/
theorem exists_open_avoiding {S : Set X} (hs : S.Finite) (x : X)
    (h : ∀ s ∈ S, ¬ s ⤳ x) : ∃ D : X.Opens, x ∈ D ∧ ∀ s ∈ S, s ∉ D := by
  induction S, hs using Set.Finite.induction_on with
  | empty => exact ⟨⊤, trivial, fun _ hs => hs.elim⟩
  | @insert s S _ _ ih =>
    obtain ⟨D, hd, hz⟩ := ih (fun t ht => h t (Set.mem_insert_of_mem _ ht))
    obtain ⟨B, hb, hx, hs⟩ :=
      not_specializes_iff_exists_open.mp (h s (Set.mem_insert _ _))
    refine ⟨D ⊓ ⟨B, hb⟩, ⟨hd, hx⟩, ?_⟩
    rintro t (rfl | ht) hmem
    · exact hs hmem.2
    · exact hz t ht hmem.1

/-- The image of a closed subset of a Noetherian scheme can be
excluded near a point if none of its points specializes there. -/
theorem exists_open_avoiding_image [NoetherianSpace Y]
    (f : Y ⟶ X) {Z : Set Y} (hZ : IsClosed Z) (x : X)
    (h : ∀ z ∈ Z, ¬ f z ⤳ x) :
    ∃ D : X.Opens, x ∈ D ∧ ∀ z ∈ Z, f z ∉ D := by
  obtain ⟨S, hs, hS, hg⟩ := finite_generators_of_closed hZ
  obtain ⟨D, hd, he⟩ := exists_open_avoiding (hs.image f) x (by
    rintro _ ⟨s, hs, rfl⟩
    exact h s (hS hs))
  refine ⟨D, hd, fun z hz hdz => ?_⟩
  obtain ⟨s, hs', hsz⟩ := hg z hz
  exact he _ ⟨_, hs', rfl⟩ ((hsz.map f.continuous).mem_open D.isOpen hdz)

/-- Any point of a closed support is a specialization of a point at
which the support agrees locally with the closure of that point. -/
theorem exists_generic_open_of_closed [NoetherianSpace X] {Z : Set X} (hZ : IsClosed Z)
    {z : X} (hz : z ∈ Z) :
    ∃ x ∈ Z, x ⤳ z ∧ ∃ D : X.Opens, x ∈ D ∧ Z ∩ D ⊆ closure {x} := by
  obtain ⟨S, hs, hS, hg⟩ := finite_generators_of_closed hZ
  obtain ⟨s, hs', hsz⟩ := hg z hz
  obtain ⟨x, hsx, hx, hmax⟩ := hs.exists_le_maximal hs'
  have he : ∀ t ∈ S \ {x}, ¬ t ⤳ x := by
    intro t ht h
    exact ht.2 (h.antisymm (hmax ht.1 h)).eq
  obtain ⟨D, hd, hd'⟩ := exists_open_avoiding hs.sdiff x he
  refine ⟨x, hS hx, (show x ⤳ s from hsx).trans hsz, D, hd, ?_⟩
  rintro w ⟨hw, hwd⟩
  obtain ⟨t, ht, htw⟩ := hg w hw
  have : t = x := by
    by_contra h
    exact hd' t ⟨ht, h⟩ (htw.mem_open D.isOpen hwd)
  exact this ▸ htw.mem_closure

end AlgebraicGeometry.Scheme.Nisnevich
