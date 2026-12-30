/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.DiscreteCokernel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianBasePoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.CoverPointStabilizerAfterPath
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FiberQuotient
public import Mathlib.Algebra.Group.Equiv.Opposite

/-! # The abelianized cokernel of a connected Galois cover -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian EtaleFundamentalGroups
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [ConnectedSpace X]
    {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    (y : Spec (.of L) ⟶ Y) (f : Y ⟶ X) [IsFiniteEtale f]
    (x : Spec (.of Ω) ⟶ X) (hW : IsGalois (mk f))

local notation "R" =>
  MonoidHom.range (ContinuousMonoidHom.toMonoidHom (abelianFundamentalGroupHom y f x))
local notation "Ab" => TopologicalAbelianization.mk
local notation "Q" => finiteEtaleGaloisCoverQuotientMonoidHom x (mk f) hW

private noncomputable def galoisAbelianCokernelData :
    { e : (TopologicalAbelianization π₁ᵉᵗ(x) ⧸ R) ≃* Group.Abelianization (Aut (mk f)) //
      ∀ (w : (fiber x).obj (mk f)) (g : π₁ᵉᵗ(x)),
        e (QuotientGroup.mk' R (Ab _ g)) = Group.Abelianization.of (Q w g).unop⁻¹ } := by
  let W := mk f
  let : IsGalois W := hW
  let s := (nonempty_fiber_iso (y ≫ f) x).some
  let w₀ := s.hom.app W (liftedFiberPointOverComposite W y)
  let i : π₁ᵉᵗ(y) →ₜ* π₁ᵉᵗ(x) :=
    (ContinuousMonoidHom.ofClass (continuousConjAut s)).comp (fundamentalGroupHom f y)
  let : TopologicalSpace (Aut W)ᵐᵒᵖ := ⊥
  let : DiscreteTopology (Aut W)ᵐᵒᵖ := ⟨rfl⟩
  let q := finiteEtaleGaloisCoverQuotientHom x W hW w₀
  have hq : Function.Surjective q :=
    finiteEtaleGaloisCoverQuotientMonoidHom_surjective x W hW w₀
  have hi : i.toMonoidHom.range = q.toMonoidHom.ker := by
    have hs : MulAction.stabilizer π₁ᵉᵗ(x) w₀ = i.toMonoidHom.range :=
      stabilizer_range_of_cover_path W y x s
    exact hs.symm.trans (finiteEtaleGaloisCoverQuotientMonoidHom_ker x W hW w₀).symm
  have hr : R = (TopologicalAbelianization.map i).toMonoidHom.range := by
    have he : abelianFundamentalGroupHom y f x = TopologicalAbelianization.map i :=
      TopologicalAbelianization.hom_ext _ _ (abelianFundamentalGroupHom_mk y f x s)
    rw [he]
  let e := TopologicalAbelianization.discreteCokernelEquiv i q hq hi
  let d := (MulEquiv.inv' (Aut W)).symm.abelianizationCongr
  refine ⟨((QuotientGroup.quotientMulEquivOfEq hr).trans e).trans d, ?_⟩
  intro w g
  obtain ⟨δ, rfl⟩ := MulAction.exists_smul_eq π₁ᵉᵗ(x) w₀ w
  obtain ⟨g, rfl⟩ := δ.asIso.conjAut.surjective g
  have hc : Ab _ (δ.asIso.conjAut g) = Ab _ g :=
    abelian_conjAut_eq x x δ.asIso (Iso.refl _) g
  rw [hc]
  have ht := galoisObjectQuotientMonoidHom_fiberIso (fiber x) (fiber x) δ.asIso W w₀ g
  change d (e (QuotientGroup.mk' _ (Ab _ g))) = _
  refine (congrArg d (TopologicalAbelianization.discreteCokernelEquiv_mk i q hq hi g)).trans ?_
  exact congrArg (fun a : (Aut W)ᵐᵒᵖ ↦ Group.Abelianization.of a.unop⁻¹) ht.symm

/-- The abelianized cokernel of a connected finite étale Galois cover is
the abstract abelianization of its group of deck transformations. -/
noncomputable def galoisAbelianCokernelEquiv (hW : IsGalois (mk f)) :
    (TopologicalAbelianization π₁ᵉᵗ(x) ⧸ R) ≃* Group.Abelianization (Aut (mk f)) :=
  (galoisAbelianCokernelData y f x hW).val

/-- Any point of the fibre computes the same map. Inversion turns the
opposite group of the pointed quotient into the group of deck transformations. -/
theorem galoisAbelianCokernelEquiv_mk (w : (fiber x).obj (mk f)) (g : π₁ᵉᵗ(x)) :
    galoisAbelianCokernelEquiv y f x hW (QuotientGroup.mk' R (Ab _ g)) =
      Group.Abelianization.of (Q w g).unop⁻¹ :=
  (galoisAbelianCokernelData y f x hW).property w g

end AlgebraicGeometry.FiniteEtale
