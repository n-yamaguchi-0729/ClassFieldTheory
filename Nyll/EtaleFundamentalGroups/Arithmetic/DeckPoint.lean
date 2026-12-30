/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Arithmetic.AffinePoint
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Integral
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FundamentalGroup
public import Nyll.SchemeTheory.FunctionFields.OpenImmersion

/-! # Algebraic points detecting a connected finite étale cover -/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace EtaleFundamentalGroups

open CategoryTheory.PreGaloisCategory AlgebraicGeometry.FiniteEtale

/-- Hilbert irreducibility on a normal arithmetic scheme. The point
can be taken over any prescribed nonempty open. -/
theorem exists_deck_point {X : Scheme.{u}} [IsIntegral X] [hN : IsNormal X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [IsDominant p]
    (Ω : Type u) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [IsGalois ℚ Ω]
    (W : FiniteEtale X) [IsConnected W] (V : X.Opens) (hV : Nonempty V.toScheme) :
    ∃ v : Spec (.of Ω) ⟶ W.left, Set.range (v ≫ W.hom : _ ⟶ X) ⊆ V ∧
      ∀ σ : Aut W, ∃ τ : Gal(Ω/ℚ),
        v ≫ σ.asIso.hom.left = Spec.map (CommRingCat.ofHom τ.toRingEquiv.toRingHom) ≫ v := by
  obtain ⟨x⟩ := hV
  obtain ⟨U, hU, hx, hu⟩ := exists_isAffineOpen_mem_and_subset (X := X)
    (U := V) (x := x.val) x.property
  have : IsAffine U.toScheme := hU
  have : Nonempty U.toScheme := ⟨⟨x.val, hx⟩⟩
  have := Scheme.Hom.isDominant_of_isOpenImmersion U.ι
  have : IsNormalIntegral X := IsNormalIntegral.of_stalks X hN.stalk_normal
  let A := (FiniteEtale.pullback U.ι).obj W
  have : IsConnected A := pullback_obj_isConnected_of_isOpenImmersion U.ι W
  let j : A.left ⟶ W.left := Limits.pullback.fst W.hom U.ι
  have : IsOpenImmersion j := inferInstanceAs
    (IsOpenImmersion (Limits.pullback.fst W.hom U.ι))
  have := isIntegral_left_of_isConnected_finiteEtale W
  have := connectedSpace_left_of_isConnected A
  have : IsIntegral A.left := isIntegral_of_isOpenImmersion j
  let f : A.left ⟶ U.toScheme := A.hom
  have : Surjective f := IsFiniteEtale.surjective f
  let H := FiniteEtale.pullback U.ι ⋙ FiniteEtale.forget _ ⋙ Over.forget _
  let g (σ : Aut W) : A.left ≅ A.left := H.mapIso σ.asIso
  have hg (σ : Aut W) : (g σ).hom ≫ f = f :=
    MorphismProperty.Over.w ((FiniteEtale.pullback U.ι).map σ.asIso.hom)
  obtain ⟨v, hv⟩ := exists_inert_affine_point (U.ι ≫ p) f Ω g hg
  refine ⟨v ≫ j, ?_, fun σ ↦ ?_⟩
  · have hj : j ≫ W.hom = f ≫ U.ι := Limits.pullback.condition
    rw [Category.assoc, hj]
    rintro _ ⟨t, rfl⟩
    exact hu (f (v t)).property
  obtain ⟨τ, ht⟩ := hv σ
  have he : (g σ).hom ≫ j = j ≫ σ.asIso.hom.left :=
    finiteEtaleBaseChange_map_left_fst U.ι ((equivStacks X).functor.map σ.asIso.hom)
  exact ⟨τ, by rw [Category.assoc, ← he, ← Category.assoc, ht, Category.assoc]⟩

end EtaleFundamentalGroups
