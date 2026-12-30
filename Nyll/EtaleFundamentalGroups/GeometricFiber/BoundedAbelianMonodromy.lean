/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.FundamentalGroup
public import Nyll.EtaleFundamentalGroups.GaloisCategories.EquivalenceFunctoriality
public import Nyll.SchemeTheory.FiniteEtale.BoundedAbelianDetection
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleEquivalence
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleGaloisCategory

/-! # Comparison of monodromy on finite étale covers

Compare the permutation representations of the two fundamental groups, so
that properties of their kernels proved by specialization apply to the
fundamental group defined by the geometric fibre in `FiniteEtale`.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory PreGaloisCategory
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [ConnectedSpace X] (x : GeometricPoint X)

/-- A lift of a geometric point and a point of its geometric fibre determine
one another, naturally in the finite étale cover. -/
def fiberStacksIso :
    (equivStacks X).functor ⋙ finiteEtaleFiberFintypeFunctor X x ≅ fiber x.hom := by
  let e (Y : FiniteEtale X) :
      ((equivStacks X).functor ⋙ finiteEtaleFiberFintypeFunctor X x).obj Y ≃
      (fiber x.hom).obj Y :=
    (show finiteEtaleFiber x ((equivStacks X).functor.obj Y) ≃ (Over.mk x.hom ⟶ Y.toComma)
      from
      { toFun := fun y ↦ Over.homMk y.val y.property
        invFun := fun f ↦ ⟨f.left, f.w⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ Over.OverMorphism.ext rfl }).trans
      (fiberObjEquivHom x.hom Y).symm
  refine NatIso.ofComponents (fun Y ↦ FintypeCat.equivEquivIso (e Y)) ?_
  intro Y Z i
  apply FintypeCat.hom_ext
  intro y
  exact (fiberObjEquivHom_symm_naturality x.hom i (Over.homMk y.val y.property)).symm

/-- The topological group comparison induced by `fiberStacksIso`. -/
def fundamentalGroupStacksEquiv : EtaleFundamentalGroup X x ≃ₜ* Aut (fiber x.hom) :=
  (autContinuousMulEquivEtaleFundamentalGroup X x).symm.trans
    (autEquivOfCompIsoOfEquivalence (equivStacks X).functor (fiberStacksIso x))

/-- The two permutation representations have corresponding kernels. -/
theorem fundamentalGroupStacksEquiv_fixes_iff (V : FiniteEtaleOver X)
    (σ : EtaleFundamentalGroup X x) :
    (∀ z : finiteEtaleFiber x V, (σ.asIso.app V).hom z = z) ↔
    ∀ z : (fiber x.hom).obj ((equivStacks X).inverse.obj V),
      fundamentalGroupStacksEquiv x σ • z = z := by
  obtain ⟨γ, rfl⟩ := (autContinuousMulEquivEtaleFundamentalGroup X x).surjective σ
  rw [fundamentalGroupStacksEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.symm_apply_apply]
  let e := (fiberStacksIso x).app ((equivStacks X).inverse.obj V)
  change (∀ z : (finiteEtaleFiberFintypeFunctor X x).obj V, γ.asIso.hom.app V z = z) ↔
    ∀ z, e.hom (γ.asIso.hom.app V (e.inv z)) = z
  constructor
  · intro h z
    exact (congrArg e.hom (h (e.inv z))).trans (FintypeCat.inv_hom_id_apply e z)
  intro h z
  apply (ConcreteCategory.bijective_of_isIso e.hom).injective
  exact (congrArg (fun a ↦ e.hom (γ.asIso.hom.app V a))
    (FintypeCat.hom_inv_id_apply e z)).symm.trans (h (e.hom z))

/-- Transport the detection property to the permutation action of the
fundamental group on an object of `FiniteEtale`. -/
theorem detectsAbelianQuotients_iff (V : FiniteEtaleOver X) (n : ℕ) :
    V.DetectsAbelianQuotients x n ↔
    ∀ σ : Aut (fiber x.hom),
      (∀ z : (fiber x.hom).obj ((equivStacks X).inverse.obj V), σ • z = z) →
      ∀ (A : Type u) [CommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A],
        (∀ a : A, a ^ n = 1) → ∀ χ : Aut (fiber x.hom) →ₜ* A, χ σ = 1 := by
  let e := fundamentalGroupStacksEquiv x
  constructor
  · intro h σ hσ A _ _ _ _ hA χ
    obtain ⟨τ, rfl⟩ := e.surjective σ
    exact h τ ((fundamentalGroupStacksEquiv_fixes_iff x V τ).mpr hσ) A hA
      (χ.comp (ContinuousMonoidHom.ofClass e))
  intro h σ hσ A _ _ _ _ hA χ
  have ht := h (e σ) ((fundamentalGroupStacksEquiv_fixes_iff x V σ).mp hσ) A hA
    (χ.comp (ContinuousMonoidHom.ofClass e.symm))
  change χ (e.symm (e σ)) = 1 at ht
  rwa [e.symm_apply_apply] at ht

end AlgebraicGeometry.FiniteEtale
