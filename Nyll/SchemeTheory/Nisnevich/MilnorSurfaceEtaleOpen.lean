/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceEtaleSymbol
public import Nyll.SchemeTheory.Nisnevich.PointExcision

/-! # Representing a local parameter flag on a punctured neighbourhood

The principal opens of two representatives cover a punctured
neighbourhood after shrinking. This follows by testing on the
generizations of the point, since the parameters generate the
maximal ideal. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

open RingMilnor RingMilnor.Surface

variable {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    (x : X) (a : ParameterFlag (X.presheaf.stalk x))

/-- Representatives of the parameters whose principal opens cover the puncture. -/
structure FlagChart where
  /-- Neighbourhood of the point. -/
  U : X.Opens
  /-- The point is in the neighbourhood. -/
  h : x ∈ U
  /-- First parameter. -/
  t : Γ(X, U)
  /-- Second parameter. -/
  s : Γ(X, U)
  /-- Germ of the first parameter. -/
  ht : X.presheaf.germ U x h t = a.t
  /-- Germ of the second parameter. -/
  hs : X.presheaf.germ U x h s = a.s
  /-- The principal opens cover the punctured neighbourhood. -/
  cover : X.basicOpen t ⊔ X.basicOpen s = U ⊓ awayPoint x

theorem flag_generization {z : X} (h : z ⤳ x) (hz : z ∈ awayPoint x) :
    IsUnit (X.presheaf.stalkSpecializes h a.t) ∨ IsUnit (X.presheaf.stalkSpecializes h a.s) := by
  obtain ⟨p, hp⟩ := exists_fromSpecStalk_eq h
  let : p.asIdeal.IsPrime := p.isPrime
  let : Algebra (X.presheaf.stalk x) (X.presheaf.stalk z) :=
    (X.presheaf.stalkSpecializes h).hom.toAlgebra
  let : IsLocalization p.asIdeal.primeCompl (X.presheaf.stalk z) :=
    isLocalization_stalk_of_specializes h p hp
  by_contra! ne
  have hn (r : X.presheaf.stalk x) (hr : ¬ IsUnit (X.presheaf.stalkSpecializes h r)) :
      r ∈ p.asIdeal := by
    by_contra hr'
    exact hr ((IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk z) p.asIdeal r).mpr hr')
  have he : p = closedPoint (X.presheaf.stalk x) := by
    apply PrimeSpectrum.ext
    refine le_antisymm (le_maximalIdeal_of_isPrime p.asIdeal) ?_
    change maximalIdeal (X.presheaf.stalk x) ≤ _
    rw [a.maximalIdeal_eq]
    exact sup_le ((Ideal.span_singleton_le_iff_mem _).mpr (hn _ ne.2))
      ((Ideal.span_singleton_le_iff_mem _).mpr (hn _ ne.1))
  rw [he, fromSpecStalk_closedPoint] at hp
  exact (mem_awayPoint x z).mp hz (specializes_of_eq hp)

section Represent

variable {U : X.Opens} (h : x ∈ U) (t s : Γ(X, U)) (ht : X.presheaf.germ U x h t = a.t)
    (hs : X.presheaf.germ U x h s = a.s)

include ht hs in
theorem flag_cover_le :
    X.basicOpen t ⊔ X.basicOpen s ≤ U ⊓ awayPoint x := by
  refine le_inf (sup_le (X.basicOpen_le t) (X.basicOpen_le s)) ?_
  intro z hz
  apply (mem_awayPoint x z).mpr
  intro hx
  rcases hx.mem_open (X.basicOpen t ⊔ X.basicOpen s).isOpen hz with hxt | hxs
  · exact a.ht.not_isUnit (ht ▸ (X.mem_basicOpen t x h).mp hxt)
  · have hm : a.s ∈ maximalIdeal (X.presheaf.stalk x) := by
      rw [a.maximalIdeal_eq]
      exact Ideal.mem_sup_left (Ideal.mem_span_singleton_self _)
    exact (mem_nonunits_iff.mp hm) (hs ▸ (X.mem_basicOpen s x h).mp hxs)

include ht hs in
theorem flag_generization_cover {z : X} (hz : z ⤳ x) (ha : z ∈ awayPoint x) :
    z ∈ X.basicOpen t ⊔ X.basicOpen s := by
  have h' := hz.mem_open U.isOpen h
  rcases flag_generization x a hz ha with ht' | hs'
  · left
    apply (X.mem_basicOpen t z h').mpr
    rw [← X.presheaf.germ_stalkSpecializes_apply h hz, ht]
    exact ht'
  · right
    apply (X.mem_basicOpen s z h').mpr
    rw [← X.presheaf.germ_stalkSpecializes_apply h hz, hs]
    exact hs'

variable [NoetherianSpace X]

include ht hs in
theorem exists_flagChart_of_sections :
    ∃ c : FlagChart x a, ∃ i : c.U ≤ U,
      c.t = X.presheaf.map (homOfLE i).op t ∧ c.s = X.presheaf.map (homOfLE i).op s := by
  obtain ⟨D, hd, hc⟩ := exists_puncture_le x (X.basicOpen t ⊔ X.basicOpen s)
    (fun _ => flag_generization_cover x a h t s ht hs)
  let V := D ⊓ U
  have hv : x ∈ V := ⟨hd, h⟩
  have i : V ≤ U := inf_le_right
  refine ⟨⟨V, hv, X.presheaf.map (homOfLE i).op t, X.presheaf.map (homOfLE i).op s,
    (X.presheaf.germ_res_apply (homOfLE i) x hv t).trans ht,
    (X.presheaf.germ_res_apply (homOfLE i) x hv s).trans hs, ?_⟩, i, rfl, rfl⟩
  rw [Scheme.basicOpen_res, Scheme.basicOpen_res, ← inf_sup_left]
  exact le_antisymm (inf_le_inf_left _ ((flag_cover_le x a h t s ht hs).trans inf_le_right))
    (le_inf inf_le_left ((inf_le_inf_right _ (show V ≤ D from inf_le_left)).trans hc))

theorem nonempty_flagChart : Nonempty (FlagChart x a) := by
  obtain ⟨D, hd, r, hr⟩ := X.presheaf.exists_germ_eq a.t
  obtain ⟨E, he, w, hw⟩ := X.presheaf.exists_germ_eq a.s
  have hx : x ∈ D ⊓ E := ⟨hd, he⟩
  have i : D ⊓ E ≤ D := inf_le_left
  have j : D ⊓ E ≤ E := inf_le_right
  obtain ⟨c, _⟩ := exists_flagChart_of_sections x a hx
    (X.presheaf.map (homOfLE i).op r) (X.presheaf.map (homOfLE j).op w)
    ((X.presheaf.germ_res_apply (homOfLE i) x hx r).trans hr)
    ((X.presheaf.germ_res_apply (homOfLE j) x hx w).trans hw)
  exact ⟨c⟩

end Represent

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
