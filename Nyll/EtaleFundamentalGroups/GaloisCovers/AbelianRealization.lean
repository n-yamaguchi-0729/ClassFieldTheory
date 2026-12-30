/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianCoverRange
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiniteQuotientRealization

/-! # Geometric realization of finite abelian quotients -/

public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian EtaleFundamentalGroups
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [ConnectedSpace X] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ X)
    (G : Type v) [Finite G] [CommGroup G] [TopologicalSpace G] [DiscreteTopology G]

/-- Realize a finite abelian quotient of the full fundamental group, keeping the
pointed quotient map and the abelianized image at every geometric point of the cover. -/
theorem exists_abelianCover_quotient_range (φ : π₁ᵉᵗ(z) →ₜ* G)
    (hφ : Function.Surjective φ) :
    ∃ (W : FiniteEtale X) (hW : IsGalois W) (_ : IsMulCommutative (Aut W))
        (w : (fiber z).obj W) (e : (Aut W)ᵐᵒᵖ ≃* G),
      e.toMonoidHom.comp (finiteEtaleGaloisCoverQuotientMonoidHom z W hW w) =
        φ.toMonoidHom ∧
      ∀ {L : Type u} [Field L] [IsSepClosed L] (y : Spec (.of L) ⟶ W.left),
        (abelianFundamentalGroupHom (Y := X) y W.hom z).toMonoidHom.range =
          (TopologicalAbelianization.lift φ).toMonoidHom.ker := by
  obtain ⟨W, hW, w, e, he⟩ := exists_galoisCover_quotient_mulEquiv z G φ hφ
  let d : Aut W ≃* G := (MulEquiv.inv' (Aut W)).trans e
  have ha : IsMulCommutative (Aut W) := .of_comm fun σ τ ↦ by
    apply d.injective
    rw [map_mul, map_mul, mul_comm]
  refine ⟨W, hW, ha, w, e, he, ?_⟩
  intro L _ _ y
  let q := finiteEtaleGaloisCoverQuotientMonoidHom z W hW w
  have hk : MulAction.stabilizer π₁ᵉᵗ(z) w =
      (TopologicalAbelianization.lift φ).toMonoidHom.ker.comap
        (TopologicalAbelianization.mk π₁ᵉᵗ(z)) := by
    have hq : q.ker = MulAction.stabilizer π₁ᵉᵗ(z) w :=
      finiteEtaleGaloisCoverQuotientMonoidHom_ker z W hW w
    rw [← hq]
    ext g
    have heg : e (q g) = φ g := DFunLike.congr_fun he g
    change q g = 1 ↔ φ g = 1
    rw [← heg, e.map_eq_one_iff]
  rw [galoisCover_abelian_range_eq_map_stabilizer z W y w, hk,
    Subgroup.map_comap_eq_self_of_surjective (TopologicalAbelianization.surjective_mk _)]

/-- A finite continuous quotient of the abelianized fundamental group is represented
by a connected abelian Galois cover with a geometric point above the given point. -/
theorem exists_abelianCover_of_surjective (φ : TopologicalAbelianization π₁ᵉᵗ(z) →ₜ* G)
    (hφ : Function.Surjective φ) :
    ∃ (W : FiniteEtale X) (_ : IsGalois W) (_ : IsMulCommutative (Aut W))
        (y : Spec (.of Ω) ⟶ W.left),
      y ≫ W.hom = z ∧
        (abelianFundamentalGroupHom (Y := X) y W.hom z).toMonoidHom.range = φ.toMonoidHom.ker ∧
        Nonempty (Aut W ≃* G) := by
  let ψ := φ.comp (TopologicalAbelianization.mkₜ π₁ᵉᵗ(z))
  have hψ : Function.Surjective ψ := hφ.comp (TopologicalAbelianization.surjective_mk _)
  obtain ⟨W, hW, ha, w, e, -, hr⟩ := exists_abelianCover_quotient_range z G ψ hψ
  let y : Spec (.of Ω) ⟶ W.left := (fiberObjEquivHom z W w).left
  refine ⟨W, hW, ha, y, (fiberObjEquivHom z W w).w, ?_, ⟨(MulEquiv.inv' (Aut W)).trans e⟩⟩
  have h : TopologicalAbelianization.lift ψ = φ := by
    apply TopologicalAbelianization.hom_ext
    intro g
    rfl
  rw [hr y, h]

/-- Every open subgroup of the abelianized fundamental group is the image of
a connected abelian Galois cover, with deck group isomorphic to the quotient. -/
theorem exists_abelianCover_of_open
    (H : Subgroup (TopologicalAbelianization π₁ᵉᵗ(z)))
    (hH : IsOpen (H : Set (TopologicalAbelianization π₁ᵉᵗ(z)))) :
    ∃ (W : FiniteEtale X) (_ : IsGalois W) (_ : IsMulCommutative (Aut W))
        (y : Spec (.of Ω) ⟶ W.left),
      y ≫ W.hom = z ∧ (abelianFundamentalGroupHom (Y := X) y W.hom z).toMonoidHom.range = H ∧
        Nonempty (Aut W ≃* (TopologicalAbelianization π₁ᵉᵗ(z) ⧸ H)) := by
  let A := TopologicalAbelianization π₁ᵉᵗ(z)
  have : DiscreteTopology (A ⧸ H) := QuotientGroup.discreteTopology hH
  have : Finite (A ⧸ H) := H.quotient_finite_of_isOpen hH
  let q : A →ₜ* (A ⧸ H) := ⟨QuotientGroup.mk' H, QuotientGroup.continuous_mk⟩
  obtain ⟨W, hW, ha, y, hy, hr, e⟩ :=
    exists_abelianCover_of_surjective z _ q (QuotientGroup.mk'_surjective H)
  exact ⟨W, hW, ha, y, hy, hr.trans (QuotientGroup.ker_mk' H), e⟩

end AlgebraicGeometry.FiniteEtale
