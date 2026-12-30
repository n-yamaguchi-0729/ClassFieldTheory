/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.DeckNorm
public import Nyll.EtaleFundamentalGroups.GeometricFiber.DeckOverComparison
public import Nyll.ProCGroups.Abelian.FiniteSetDetection

/-! # Deck invariance of detected torsion classes -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian
open EtaleFundamentalGroups

namespace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [ConnectedSpace X] (W : FiniteEtale X) [ConnectedSpace W.left]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (y : Spec (.of Ω) ⟶ W.left)
    {D : Type*} [Group D] [TopologicalSpace D] [IsTopologicalGroup D] [CompactSpace D]

local instance : ConnectedSpace ((Functor.fromPUnit X).obj W.right : Scheme) :=
  inferInstanceAs (ConnectedSpace X)

/-- If the ambient abelianization separates the `n`-torsion of a normal
subgroup, its `n`-torsion classes lift to deck-invariant classes on every
Galois cover containing that subgroup. -/
theorem abelianFundamentalGroupHom_deck_eq_of_injOn
    (x : Spec (.of Ω) ⟶ X) (hp : y ≫ W.hom = x)
    (hW : IsGalois W) (u : D →ₜ* π₁ᵉᵗ(y)) (n : ℕ) :
    let i := (pointedFundamentalGroupHom W.hom y x hp).comp u
    Function.Injective i → i.toMonoidHom.range.Normal →
    Set.InjOn (TopologicalAbelianization.map i) {a | a ^ n = 1} →
    ∀ a : TopologicalAbelianization D, a ^ n = 1 → ∀ σ : Aut W,
      abelianFundamentalGroupHom y (deckSchemeIso W σ).hom y
        (TopologicalAbelianization.map u a) = TopologicalAbelianization.map u a := by
  subst x
  intro i hi hn hs a ha σ
  obtain ⟨d, rfl⟩ := TopologicalAbelianization.surjective_mk _ a
  let q := finiteEtaleGaloisCoverQuotientMonoidHom (y ≫ W.hom) W hW (liftedFiberPoint W y)
  obtain ⟨g, hg⟩ := finiteEtaleGaloisCoverQuotientMonoidHom_surjective
    (y ≫ W.hom) W hW (liftedFiberPoint W y) (MulOpposite.op (σ⁻¹))
  have hσ : (q g).unop⁻¹ = σ :=
    (congrArg (fun z : (Aut W)ᵐᵒᵖ ↦ z.unop⁻¹) hg).trans (inv_inv σ)
  obtain ⟨t, ht⟩ : ∃ t : pullback (deckSchemeIso W σ).hom ⋙ fiber y ≅ fiber y,
      ∀ v : π₁ᵉᵗ(y), fundamentalGroupHom W.hom y
        (autHomOfCompIso (pullback (deckSchemeIso W σ).hom) t v) =
        g * fundamentalGroupHom W.hom y v * g⁻¹ := by
    rw [← hσ]
    exact exists_inverseDeckPointedAction W hW y g
  obtain ⟨d', he, hd⟩ := exists_conjugate_eq_of_injOn_abelianization i hi hn n hs d ha g
  have h' : autHomOfCompIso (pullback (deckSchemeIso W σ).hom) t (u d) = u d' :=
    (fundamentalGroupHom_injective_and_index_eq_finrank W y).1 ((ht _).trans he.symm)
  rw [TopologicalAbelianization.map_apply_mk, abelianFundamentalGroupHom_deck W y _ t, h']
  exact congrArg (TopologicalAbelianization.map u) hd

end AlgebraicGeometry.FiniteEtale
