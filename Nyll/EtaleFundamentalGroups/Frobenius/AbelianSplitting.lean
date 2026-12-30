/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.FieldPoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianCoverRange
import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianTrivialization
import Nyll.GaloisCohomology.Topology.FrobeniusGenerator

/-! # Lifting a finite-field point through a Galois cover -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} {E : Type u} [Field E]
    (x : Spec (.of E) ⟶ X) (W : FiniteEtale X)

private theorem lift_of_fixed {L : Type u} [Field L] [IsSepClosed L]
    (a : Spec (.of L) ⟶ Spec (.of E)) (w : (fiber (a ≫ x)).obj W)
    (hw : ∀ g : π₁ᵉᵗ(a), fundamentalGroupHom x a g • w = w) :
    ∃ j : Spec (.of E) ⟶ W.left, j ≫ W.hom = x := by
  let e := (pullbackFiberIso x a).hom.app W
  obtain ⟨b, rfl⟩ : ∃ b : (fiber a).obj ((pullback x).obj W), e b = w :=
    (ConcreteCategory.bijective_of_isIso e).surjective w
  have hb (g : π₁ᵉᵗ(a)) : g • b = b := by
    apply (ConcreteCategory.bijective_of_isIso e).injective
    exact (pullbackFiberIso_hom_fundamentalGroupHom_apply x a g W b).trans (hw g)
  obtain ⟨s, hs⟩ := (exists_section_iff_exists_fiber_fixed a ((pullback x).obj W)).mpr ⟨b, hb⟩
  let s' : Spec (.of E) ⟶ Limits.pullback W.hom x := s
  refine ⟨s' ≫ Limits.pullback.fst W.hom x, ?_⟩
  change s' ≫ Limits.pullback.snd W.hom x = 𝟙 _ at hs
  rw [Category.assoc, Limits.pullback.condition, ← Category.assoc, hs, Category.id_comp]

variable [IsIntegral X] [Finite E] [IsGalois W]

/-- A finite-field point lifts to a Galois cover over the same field precisely
when its arithmetic Frobenius fixes a given geometric point above it. -/
theorem fieldFrobenius_fixed_iff_lift (L : Type u) [Field L] [Algebra E L]
    [IsSepClosure E L] [IsSepClosed L] (w : (fiber (ξ E L ≫ x)).obj W) :
    let := Fintype.ofFinite E
    fieldSourceAbsoluteGaloisHom E L x (FiniteField.frobeniusAlgEquivOfAlgebraic E L) • w = w ↔
      ∃ j : Spec (.of E) ⟶ W.left, j ≫ W.hom = x := by
  intro fin
  let F := fieldSourceAbsoluteGaloisHom E L x
  let H := MulAction.stabilizer π₁ᵉᵗ(ξ E L ≫ x) w
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic E L
  constructor
  · intro h
    have hs : Subgroup.zpowers σ ≤ H.comap F.toMonoidHom := Subgroup.zpowers_le.mpr h
    have hc : IsClosed (H : Set π₁ᵉᵗ(ξ E L ≫ x)) :=
      H.isClosed_of_isOpen (stabilizer_isOpen _ w)
    apply lift_of_fixed x W (ξ E L) w
    intro g
    obtain ⟨a, rfl⟩ := (suppliedGaloisEquivFundamentalGroup E L).surjective g
    exact Subgroup.topologicalClosure_minimal _ hs (hc.preimage F.continuous)
      (GaloisCohomology.dense_frobenius_zpowers E L a)
  · rintro ⟨j, hj⟩
    obtain ⟨v, hv⟩ := exists_fixed_of_lift W x j hj (ξ E L)
    change F σ ∈ MulAction.stabilizer π₁ᵉᵗ(ξ E L ≫ x) w
    rw [stabilizer_eq_of_isGalois (fiber _) W w v]
    exact hv ((suppliedGaloisEquivFundamentalGroup E L) σ)

/-- For an abelian Galois cover, membership of the Frobenius class in
the abelianized image is equivalent to an actual lift of the field point. -/
theorem fieldPointFrobenius_mem_range_iff_lift [IsMulCommutative (Aut W)]
    {Ω M : Type u} [Field Ω] [IsSepClosed Ω] [Field M] [IsSepClosed M]
    (z : Spec (.of Ω) ⟶ X) (y : Spec (.of M) ⟶ W.left) :
    fieldPointFrobenius z x ∈ (abelianFundamentalGroupHom (Y := X) y W.hom z).toMonoidHom.range ↔
      ∃ j : Spec (.of E) ⟶ W.left, j ≫ W.hom = x := by
  let L := SeparableClosure E
  let t := (nonempty_fiber_iso (ξ E L ≫ x) z).some
  let w : (fiber z).obj W := Classical.arbitrary _
  let := Fintype.ofFinite E
  refine Iff.trans ?_ (fieldFrobenius_fixed_iff_lift x W L ((t.app W).inv w))
  rw [fieldPointFrobenius_eq z x L t]
  let F := fieldSourceAbsoluteGaloisHom E L x
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic E L
  let R := (abelianFundamentalGroupHom (Y := X) y W.hom z).toMonoidHom.range
  change t.conjAut (F σ) ∈ R.comap (TopologicalAbelianization.mk _) ↔
    F σ ∈ MulAction.stabilizer π₁ᵉᵗ(ξ E L ≫ x) ((t.app W).inv w)
  rw [stabilizer_of_fiberIso_inv W _ _ t w, ← abelianCover_comap_range_eq_stabilizer z W y w]
  rfl

end AlgebraicGeometry.FiniteEtale
