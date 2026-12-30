/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.MarkedParameters
import Nyll.GaloisCohomology.HilbertianFields.Galois.Specialization.IntegralOrbit

/-! # An inert specialization with prescribed rational branches -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

variable {X : Scheme.{u}} [IsIntegral X] [IsAffine X] [hN : IsNormal X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] [IsDominant p]
    (hr : ∀ x : closedPoints X, IsRegularLocalRing (X.presheaf.stalk x.val))
    (s : Set (closedPoints X)) [Finite s]

include hr in
/-- An algebraic point realizing all deck transformations while its
closure admits rational branches through the given closed points. -/
theorem exists_marked_deck_point (j₀ : s)
    (Ω : Type u) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [IsGalois ℚ Ω]
    (W : FiniteEtale X) [IsConnected W] :
    ∃ v : Spec (.of Ω) ⟶ W.left,
      (∀ j : s, HasBranch p j.val ((v ≫ W.hom) (genericPoint _))) ∧
      ∀ σ : Aut W, ∃ τ : Gal(Ω/ℚ),
        v ≫ σ.asIso.hom.left = Spec.map (CommRingCat.ofHom τ.toRingEquiv.toRingHom) ≫ v := by
  have : IsNormalIntegral X := IsNormalIntegral.of_stalks X hN.stalk_normal
  have := EtaleFundamentalGroups.isIntegral_left_of_isConnected_finiteEtale W
  let f : W.left ⟶ X := W.hom
  have : IsAffine W.left := isAffine_of_isAffineHom f
  have : Surjective f := IsFiniteEtale.surjective f
  have : IsSchemeTheoreticallyDominant f :=
    (isSchemeTheoreticallyDominant_iff_isDominant f).mpr inferInstance
  obtain ⟨_, _⟩ := EtaleFundamentalGroups.arithmetic_section_domain p
  obtain ⟨_, _⟩ := EtaleFundamentalGroups.arithmetic_section_domain (f ≫ p)
  let : Algebra Γ(X, ⊤) Γ(W.left, ⊤) := f.appTop.hom.toAlgebra
  have : Module.Finite Γ(X, ⊤) Γ(W.left, ⊤) := f.finite_appTop
  have : FaithfulSMul Γ(X, ⊤) Γ(W.left, ⊤) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (f.app_injective ⊤)
  let n := Cardinal.toNat (Algebra.trdeg ℤ Γ(X, ⊤))
  have hn : Algebra.trdeg ℤ Γ(W.left, ⊤) ≤ n := by
    have h : Algebra.trdeg ℤ Γ(X, ⊤) + Algebra.trdeg Γ(X, ⊤) Γ(W.left, ⊤) =
        Algebra.trdeg ℤ Γ(W.left, ⊤) := trdeg_add_eq ℤ Γ(X, ⊤)
    rw [trdeg_eq_zero (R := Γ(X, ⊤)), add_zero] at h
    rw [← h]
    exact (Cardinal.cast_toNat_eq_iff_lt_aleph0.mpr trdeg_lt_aleph0_of_finiteType).symm.le
  obtain ⟨y, N, hN', h⟩ := exists_marked_parameters p hr s Ω W (n := n) rfl
  choose φ hb he using h
  let b (a : Fin n → ℤ) (j : s × Aut W) := (φ a j.1).comp j.2.asIso.hom.left.appTop.hom
  have hφ (a : Fin n → ℤ) (j : s) (r : Γ(W.left, ⊤)) : b a (j, 1) r = φ a j r := by
    change φ a j ((𝟙 W.left : W.left ⟶ W.left).appTop r) = _
    rw [Scheme.Hom.id_appTop]
    rfl
  have hy (a : Fin n → ℤ) (j : s × Aut W) (i : Fin n) :
      b a j (f.appTop (y i)) = ((N * a i : ℤ) : Ω) := by
    have hg : j.2.asIso.hom.left ≫ f = f := j.2.asIso.hom.w
    have hg' : j.2.asIso.hom.left.appTop (f.appTop (y i)) = f.appTop (y i) :=
      (ConcreteCategory.congr_hom (Scheme.Hom.comp_appTop j.2.asIso.hom.left f) (y i)).symm.trans
        (congrArg (fun k : W.left ⟶ X ↦ k.appTop (y i)) hg)
    exact (congrArg (φ a j.1) hg').trans (he a j.1 i)
  obtain ⟨a, ha⟩ := HilbertianFields.exists_conjugate_branches
    (fun i ↦ f.appTop (y i)) hn N hN' b hy
  let v (j : s) := Spec.map (CommRingCat.ofHom (φ a j)) ≫ W.left.isoSpec.inv
  have hv (j : s) (σ : Aut W) : ∃ τ : Gal(Ω/ℚ),
      v j ≫ σ.asIso.hom.left = Spec.map (CommRingCat.ofHom τ.toRingEquiv.toRingHom) ≫ v j₀ := by
    obtain ⟨τ, ht⟩ := ha (j₀, 1) (j, σ)
    refine ⟨τ, ?_⟩
    dsimp only [v]
    rw [Category.assoc, ← Scheme.isoSpec_inv_naturality, ← Category.assoc,
      ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    congr 2
    exact CommRingCat.hom_ext (RingHom.ext fun r ↦
      (ht r).symm.trans (congrArg τ (hφ a j₀ r)))
  refine ⟨v j₀, fun j ↦ ?_, hv j₀⟩
  obtain ⟨τ, ht⟩ := hv j 1
  let u := Spec.map (CommRingCat.ofHom τ.toRingEquiv.toRingHom)
  change v j ≫ 𝟙 _ = u ≫ v j₀ at ht
  rw [Category.comp_id] at ht
  have hu : u (genericPoint _) = genericPoint _ := Subsingleton.elim _ _
  have h₀ : specialization W (φ a j) = (v j₀ ≫ W.hom) (genericPoint _) := by
    unfold specialization
    rw [← Category.assoc]
    change (v j ≫ W.hom) _ = _
    rw [ht, Category.assoc, Scheme.Hom.comp_apply u, hu]
  exact h₀ ▸ hb a j

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
