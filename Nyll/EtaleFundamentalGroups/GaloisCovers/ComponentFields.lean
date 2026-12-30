/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.ComponentLift

/-! # Lifts of geometric points from a specified component field -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

variable {X T : Scheme.{u}} [ConnectedSpace X]

variable {K L Ω : Type u} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω]

local notation "iKL" => Spec.map (CommRingCat.ofHom (algebraMap K L))
local notation "iKΩ" => Spec.map (CommRingCat.ofHom (algebraMap K Ω))

@[reassoc]
theorem specMap_algHom_comp_algebraMap (r : L →ₐ[K] Ω) :
    Spec.map (CommRingCat.ofHom r.toRingHom) ≫ iKL = iKΩ := by
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact r.commutes x

omit [ConnectedSpace X] in
/-- Composing two inclusions of fibres is still an inclusion of the fibre. -/
theorem mono_component_field_lift {Y S : Scheme.{u}} (i : T ⟶ X)
    (f : S ⟶ T) (g : Y ⟶ X) (j : S ⟶ Y) (h : j ≫ g = f ≫ i)
    [Mono (Limits.pullback.lift j f h)]
    (b : Spec (.of K) ⟶ T) (a : Spec (.of L) ⟶ S) (ha : a ≫ f = iKL ≫ b)
    [Mono (Limits.pullback.lift a iKL ha)] (he : (a ≫ j) ≫ g = iKL ≫ b ≫ i) :
    Mono (Limits.pullback.lift (a ≫ j) iKL he) where
  right_cancellation {Z} r s e := by
    have e₁ := congrArg (fun t => t ≫ Limits.pullback.fst g (b ≫ i)) e
    have e₂ := congrArg (fun t => t ≫ Limits.pullback.snd g (b ≫ i)) e
    simp only [Category.assoc, Limits.pullback.lift_fst, Limits.pullback.lift_snd] at e₁ e₂
    apply (cancel_mono (Limits.pullback.lift a iKL ha)).mp
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Limits.pullback.lift_fst]
      apply (cancel_mono (Limits.pullback.lift j f h)).mp
      apply Limits.pullback.hom_ext
      · simpa only [Category.assoc, Limits.pullback.lift_fst] using e₁
      · simp only [Category.assoc, Limits.pullback.lift_snd, ha]
        rw [← Category.assoc r iKL, ← Category.assoc s iKL, e₂]
    · simpa only [Category.assoc, Limits.pullback.lift_snd] using e₂

variable (W : FiniteEtale X) [IsGalois W] (b : Spec (.of K) ⟶ X)
    (a : Spec (.of L) ⟶ W.left) (h : a ≫ W.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) ≫ b)
    [Mono (Limits.pullback.lift a (Spec.map (CommRingCat.ofHom (algebraMap K L))) h)]

include h in
/-- Every geometric lift through the Galois cover is induced from the
same component field, by a map distinguishing all its embeddings. -/
theorem exists_separating_lift [IsSepClosed Ω] (u : L →ₐ[K] Ω)
    (y : Spec (.of Ω) ⟶ W.left) (hy : y ≫ W.hom = iKΩ ≫ b) :
    ∃ z : Spec (.of L) ⟶ W.left, z ≫ W.hom = iKL ≫ b ∧
      Spec.map (CommRingCat.ofHom u.toRingHom) ≫ z = y ∧
      ∀ r s : L →ₐ[K] Ω, Spec.map (CommRingCat.ofHom r.toRingHom) ≫ z =
        Spec.map (CommRingCat.ofHom s.toRingHom) ≫ z → r = s := by
  obtain ⟨δ, hδ⟩ := exists_galois_deck_of_lifts W
    (Spec.map (CommRingCat.ofHom u.toRingHom) ≫ a) y (by
      rw [Category.assoc, h, specMap_algHom_comp_algebraMap_assoc, hy])
  let e := δ.asIso.hom.left
  have he : e ≫ W.hom = W.hom := MorphismProperty.Over.w _
  have he' : e ≫ δ.asIso.inv.left = 𝟙 _ :=
    congrArg (fun m : W ⟶ W => m.left) δ.asIso.hom_inv_id
  have : Mono e := ⟨fun {Z} r s ers => by
    have h' := congrArg (fun t => t ≫ δ.asIso.inv.left) ers
    simpa only [Category.assoc, he', Category.comp_id] using h'⟩
  refine ⟨a ≫ e, by rw [Category.assoc, he, h], (Category.assoc _ _ _).symm.trans hδ, ?_⟩
  intro r s hrs
  have eq : Spec.map (CommRingCat.ofHom r.toRingHom) =
      Spec.map (CommRingCat.ofHom s.toRingHom) := by
    apply (cancel_mono (Limits.pullback.lift a iKL h)).mp
    apply Limits.pullback.hom_ext
    · rw [Category.assoc, Category.assoc, Limits.pullback.lift_fst]
      apply (cancel_mono e).mp
      simpa only [Category.assoc] using hrs
    · simp only [Category.assoc, Limits.pullback.lift_snd, specMap_algHom_comp_algebraMap]
  ext x
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective eq)) x

end AlgebraicGeometry.FiniteEtale
