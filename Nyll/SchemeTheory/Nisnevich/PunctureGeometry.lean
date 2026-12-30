/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.Punctures
public import Nyll.SchemeTheory.Nisnevich.ClosedSupports
public import StacksFrontier.AlgebraicGeometry.Properties.NormalStalkDvr

/-! # Prime divisors through a point of codimension two

On a punctured neighbourhood of the point, the closures of finitely
many distinct prime divisors through it can be made disjoint. The
statements concern arbitrary points of codimension two, including
non-closed ones. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}

/-- The generic points of prime divisors containing `x`. -/
abbrev Branch (x : X) := {y : X // y ⤳ x ∧ coheight y = 1}

theorem Branch.dvr [IsLocallyNoetherian X] [IsNormal X] (p : Branch x) :
    IsDiscreteValuationRing (X.presheaf.stalk p.val) :=
  isDiscreteValuationRing_stalk_of_coheight_eq_one p.property.2

theorem Branch.eq_of_specializes {p q : Branch x} (h : p.val ⤳ q.val) : p = q := by
  apply Subtype.ext
  by_contra ne
  have hlt : q.val < p.val := ⟨h, fun e => ne (h.antisymm e).eq⟩
  have hc := coheight_strictAnti hlt (by rw [p.property.2]; exact ENat.one_lt_top)
  rw [p.property.2, q.property.2] at hc
  exact lt_irrefl _ hc

theorem exists_puncture_le [NoetherianSpace X] (x : X) (D : X.Opens)
    (h : ∀ z : X, z ⤳ x → z ∈ awayPoint x → z ∈ D) :
    ∃ U : X.Opens, x ∈ U ∧ U ⊓ awayPoint x ≤ D := by
  let A := awayPoint x
  have : NoetherianSpace A.toScheme := A.ι.isOpenEmbedding.isInducing.noetherianSpace
  have hn : ∀ z ∈ ((A.ι ⁻¹ᵁ D : A.toScheme.Opens) : Set A.toScheme)ᶜ, ¬ A.ι z ⤳ x :=
    fun z hz he => hz (h _ he z.property)
  obtain ⟨U, hu, he⟩ := exists_open_avoiding_image A.ι (A.ι ⁻¹ᵁ D).isOpen.isClosed_compl x hn
  exact ⟨U, hu, fun z hz => by
    by_contra h'
    exact he ⟨z, hz.2⟩ h' hz.1⟩

variable (hd : coheight x = 2)

include hd in
theorem Branch.mem (p : Branch x) (h : x ∈ U) : p.val ∈ U ⊓ awayPoint x := by
  refine ⟨p.property.1.mem_open U.isOpen h, (mem_awayPoint _ _).mpr fun e => ?_⟩
  have he := (p.property.1.antisymm e).eq
  exact (by decide : (1 : ℕ∞) ≠ 2) ((p.property.2.symm.trans (congrArg coheight he)).trans hd)

include hd in
theorem Branch.eq_of_intermediate (p : Branch x) {z : X} (h : z ⤳ x)
    (hz : z ∈ awayPoint x) (hp : p.val ⤳ z) : p.val = z := by
  by_contra ne
  have h₁ : x < z := ⟨h, (mem_awayPoint _ _).mp hz⟩
  have h₂ : z < p.val := ⟨hp, fun e => ne (hp.antisymm e).eq⟩
  have hc := (add_le_add_left (coheight_add_one_le h₂) 1).trans (coheight_add_one_le h₁)
  rw [p.property.2, hd] at hc
  exact (by decide : ¬ (1 : ℕ∞) + 1 + 1 ≤ 2) hc

include hd in
theorem Branch.exists_near [NoetherianSpace X] (p : Branch x) (D : X.Opens) (h : p.val ∈ D) :
    ∃ U : X.Opens, x ∈ U ∧ U ⊓ awayPoint x ≤ D ⊔ awayPoint p.val := by
  apply exists_puncture_le
  intro z hz h'
  by_cases he : p.val ⤳ z
  · exact Or.inl (p.eq_of_intermediate hd hz h' he ▸ h)
  exact Or.inr ((mem_awayPoint _ _).mpr he)

variable [IsIntegral X]

theorem generic_coheight (X : Scheme.{u}) [IsIntegral X] :
    coheight (genericPoint X) = 0 :=
  coheight_eq_zero.mpr fun _ _ => genericPoint_specializes _

theorem generic_away_of_positive (h : 0 < coheight x) : genericPoint X ∈ awayPoint x := by
  apply (mem_awayPoint _ _).mpr
  intro e
  have he := (e.antisymm (genericPoint_specializes _)).eq
  rw [he, generic_coheight] at h
  exact lt_irrefl _ h

include hd in
theorem generic_mem (h : x ∈ U) : genericPoint X ∈ U ⊓ awayPoint x :=
  ⟨(genericPoint_specializes x).mem_open U.isOpen h,
    generic_away_of_positive (by rw [hd]; decide)⟩

include hd in
theorem coheight_of_strict {y : X} (hy : y ⤳ x) (h : y ∈ awayPoint x)
    (hn : y ≠ genericPoint X) : coheight y = 1 := by
  have ht : y < genericPoint X :=
    ⟨genericPoint_specializes y, fun e => hn ((show y ⤳ genericPoint X from e).antisymm
      (genericPoint_specializes y)).eq⟩
  have hs : x < y := ⟨hy, (mem_awayPoint _ _).mp h⟩
  have h₁ := coheight_add_one_le ht
  rw [generic_coheight, zero_add] at h₁
  have h₂ := coheight_add_one_le hs
  rw [hd] at h₂
  exact le_antisymm ((ENat.add_le_add_iff_right ENat.one_ne_top).mp h₂) h₁

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
