/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.IncidentCurve
public import Nyll.EtaleFundamentalGroups.Frobenius.MarkedOpen
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Inert closed curves on arbitrary smooth varieties -/

public section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p]
    [QuasiCompact p] [IsSeparated p] {z : Spec (.of Ω) ⟶ X}
    {G : Type v} [Group G] [TopologicalSpace G] [Finite G] [DiscreteTopology G]
    (δ : π₁ᵉᵗ(z) →ₜ* G)

include p in
omit [QuasiCompact p] [IsSeparated p] in
/-- After restricting to any nonempty open, all elements of the original
finite quotient are still represented by Frobenius elements there. -/
theorem representatives_in_open (hs : Function.Surjective δ)
    {Y : Scheme.{u}} [IsIntegral Y] (j : Y ⟶ X) [IsOpenImmersion j] :
    ∃ S : Set Y, S.Finite ∧ HasFrobeniusRepresentatives δ (j '' S) := by
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := Smooth.isNormalIntegral_of_isIntegral p
  let y := Y.genericExtensionMorphism (AlgebraicClosure Y.functionField)
  let s := (nonempty_fiber_iso (y ≫ j) z).some
  have h : Function.Surjective (pullbackQuotient δ j y s) :=
    hs.comp (s.conjAut.surjective.comp (fundamentalGroupHom_surjective_of_isOpenImmersion j y))
  obtain ⟨S, hS, hr⟩ := exists_finite_frobenius_representatives _
    (dense_fieldFrobeniusElements_smooth (j ≫ p) y) h
  refine ⟨S, hS, ?_⟩
  intro g
  obtain ⟨E, _, _, x, a, hx, ha, he⟩ := hr g
  refine ⟨E, inferInstance, inferInstance, x ≫ j, _, ?_, (ha.map j).conjAut z s, he⟩
  rintro _ ⟨b, rfl⟩
  exact Set.mem_image_of_mem j (hx (Set.mem_range_self b))

/-- Simultaneous lifts to the normalization of a closed curve, on
a fixed open independent of the finite set and the coprimality condition. -/
theorem exists_marked_normalized_open (hd : 0 < topologicalKrullDim X) :
    ∃ (Y : Scheme.{u}) (j : Y ⟶ X), IsIntegral Y ∧ IsOpenImmersion j ∧
      ∀ {S : Set Y}, S.Finite → ∀ m : ℕ, 0 < m →
        ∃ (n : ℕ) (C : ClosedCurve p), 0 < n ∧ Nat.Coprime n m ∧
          C.inclusion.LiftsFiniteFieldPoints (j '' S) n := by
  obtain ⟨Y, j, _, _, hy⟩ := exists_marked_open p hd
  refine ⟨Y, j, inferInstance, inferInstance, ?_⟩
  intro S hS m hm
  obtain ⟨n, D, i, hnpos, hc, _, _, hsm, hl⟩ := hy hS m hm
  have : Smooth (i ≫ j ≫ p) := SmoothOfRelativeDimension.smooth 1 _
  have := Smooth.isNormalIntegral_of_isIntegral (i ≫ j ≫ p)
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := IsNormalIntegral.isNormal D
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have : IsNoetherian X := ⟨⟩
  have : NoetherianSpace Y := j.isOpenEmbedding.isEmbedding.noetherianSpace
  have hdD : topologicalKrullDim D = 1 := by
    simpa only [Nat.cast_one] using
      topologicalKrullDim_eq_of_smoothOfRelativeDimension (i ≫ j ≫ p) 1
  obtain ⟨C, b, hb⟩ := exists_normalized_closure p (i ≫ j) hdD
  have hC : C.inclusion.LiftsFiniteFieldPoints (j '' S) n := by
    intro E _ _ x hx
    have ht : Set.range x ⊆ Set.range j := hx.trans (Set.image_subset_range _ _)
    let y := IsOpenImmersion.lift j x ht
    have he : y ≫ j = x := IsOpenImmersion.lift_fac j x ht
    have hu : Set.range y ⊆ S := by
      rintro _ ⟨a, rfl⟩
      obtain ⟨d, hd', hd''⟩ := hx (Set.mem_range_self a)
      have h : d = y a := j.isOpenEmbedding.injective
        (hd''.trans (by rw [← Scheme.Hom.comp_apply, he]))
      exact h ▸ hd'
    obtain ⟨F, _, _, _, u, hv, hn⟩ := hl y hu
    refine ⟨F, inferInstance, inferInstance, inferInstance, u ≫ b, ?_, hn⟩
    rw [Category.assoc, hb, ← Category.assoc, hv, Category.assoc, he]
  exact ⟨n, C, hnpos, hc, hC⟩

/-- A single normalized integral closed curve detects any prescribed
finite quotient. The conclusion holds for every choice of lift of the
base point and every path, including for nonabelian quotients. -/
theorem exists_inert_normalized (hd : 0 < topologicalKrullDim X) (hs : Function.Surjective δ) :
    ∃ C : ClosedCurve p, ∀ {L : Type u} [Field L] [IsSepClosed L]
      (w : Spec (.of L) ⟶ C.normalized) (s : fiber (w ≫ C.inclusion) ≅ fiber z),
      Function.Surjective (pullbackQuotient δ C.inclusion w s) := by
  obtain ⟨Y, j, _, _, hy⟩ := exists_marked_normalized_open p hd
  obtain ⟨S, hS, hr⟩ := representatives_in_open p δ hs j
  obtain ⟨_, C, _, hc, hC⟩ := hy hS (Nat.card G) Nat.card_pos
  exact ⟨C, fun w s ↦ hr.surjective hc hC w s⟩

end HigherDimensionalClassFieldTheory.Wiesend
