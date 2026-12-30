/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorStalk
public import Nyll.SchemeTheory.Nisnevich.MilnorCongruenceGerms
public import Nyll.SchemeTheory.Divisors.SubschemeStalk
public import Nyll.SchemeTheory.Divisors.LocalComplement

/-! # Milnor congruence germs on a closed immersion -/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor TopologicalSpace

variable {X Y : Scheme.{u}} (I : X.IdealSheafData) {d : ℕ}

theorem stalkIdeal_ne_bot_of_generic [IsIntegral X] (hi : genericPoint X ∉ I.support) (x : X) :
    I.stalkIdeal x ≠ ⊥ := by
  have h : genericPoint X ∈ Set.range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact genericPoint_specializes x
  obtain ⟨p, hp⟩ := h
  intro e
  exact hi (hp ▸ (I.mem_support_fromSpecStalk_iff_stalkIdeal_le x p).mpr (e ▸ bot_le))

theorem stalkIdeal_ne_top_of_mem (x : X) (hx : x ∈ I.support) : I.stalkIdeal x ≠ ⊤ :=
  fun h => (I.stalkIdeal_eq_top_iff.mp h) hx

variable (f : Y ⟶ X) [IsClosedImmersion f]

theorem range_of_mem_support_ker (x : X) (hx : x ∈ f.ker.support) : x ∈ Set.range f := by
  change x ∈ (f.ker.support : Set X) at hx
  rwa [Hom.support_ker, f.isClosedEmbedding.isClosed_range.closure_eq] at hx

theorem ker_appTop_le_stalk (x : X) :
    RingHom.ker f.appTop.hom ≤
      (f.ker.stalkIdeal x).comap (X.presheaf.germ ⊤ x trivial).hom := by
  by_cases hx : x ∈ f.ker.support
  · obtain ⟨y, rfl⟩ := range_of_mem_support_ker f x hx
    rw [← f.ker_stalkMap_eq_stalkIdeal]
    intro a ha
    have h : f.app ⊤ a = 0 := ha
    change f.stalkMap y (X.presheaf.germ ⊤ (f y) trivial a) = 0
    exact (f.germ_stalkMap_apply ⊤ y trivial a).trans
      ((congrArg (Y.presheaf.germ (f ⁻¹ᵁ ⊤) y trivial) h).trans (map_zero _))
  rw [f.ker.stalkIdeal_eq_top_of_notMem_support hx, Ideal.comap_top]
  exact le_top

/-- A congruence germ extends to a Milnor class restricting to zero on
the closed subscheme over some open neighbourhood. -/
theorem exists_zero_reduction_germ (x : X) (hx : x ∈ f.ker.support)
    (a : K (X.presheaf.stalk x) d) (ha : a ∈ congruence (f.ker.stalkIdeal x) d) :
    ∃ (D : X.Opens) (h : x ∈ D) (b : K Γ(X, D) d),
      RingMilnor.map (X.presheaf.germ D x h).hom d b = a ∧
      RingMilnor.map (f.app D).hom d b = 0 := by
  obtain ⟨y, rfl⟩ := range_of_mem_support_ker f x hx
  obtain ⟨A, hA, b, rfl⟩ := exists_milnorGerm (f y) a
  rw [← f.ker_stalkMap_eq_stalkIdeal] at ha
  have h := congruence_ker_le_ker_map (f.stalkMap y).hom d ha
  have he := congrArg CommRingCat.Hom.hom (f.germ_stalkMap A y hA)
  simp only [CommRingCat.hom_comp] at he
  rw [AddMonoidHom.mem_ker, ← AddMonoidHom.comp_apply, ← RingMilnor.map_comp, he,
    RingMilnor.map_comp, AddMonoidHom.comp_apply] at h
  obtain ⟨B, hB, j, hj⟩ := (milnorGerm_eq_zero_iff _ _).mp h
  obtain ⟨V, hV, hv⟩ := f.isClosedEmbedding.isInducing.isOpen_iff.mp B.isOpen
  let D := A ⊓ (⟨V, hV⟩ : X.Opens)
  have hd : f y ∈ D := ⟨hA, show y ∈ f ⁻¹' V from hv.symm ▸ hB⟩
  have i : D ≤ A := inf_le_left
  have k : f ⁻¹ᵁ D ≤ B := fun z hz =>
    show z ∈ (B : Set Y) from hv ▸ (show z ∈ f ⁻¹' V from hz.2)
  refine ⟨D, hd, _, milnorGerm_res hd i b, ?_⟩
  have hn := congrArg CommRingCat.Hom.hom (f.naturality (homOfLE i).op)
  simp only [CommRingCat.hom_comp] at hn
  rw [← AddMonoidHom.comp_apply, ← RingMilnor.map_comp, hn]
  have he' : ((Y.presheaf.map (homOfLE k).op).hom.comp
      (Y.presheaf.map (homOfLE j).op).hom) =
      (Y.presheaf.map (homOfLE (k.trans j)).op).hom := by
    rw [← CommRingCat.hom_comp, ← Y.presheaf.map_comp]
    rfl
  rw [RingMilnor.map_comp, AddMonoidHom.comp_apply]
  change RingMilnor.map (Y.presheaf.map (homOfLE (k.trans j)).op).hom d _ = _
  rw [← he', RingMilnor.map_comp, AddMonoidHom.comp_apply, hj, map_zero]

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
