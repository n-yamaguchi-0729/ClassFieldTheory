/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.MorphismMap
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleRestriction

/-! # Detecting bounded abelian quotients by monodromy

A finite étale cover detects the finite abelian quotients of exponent dividing
`n` if the kernel of its permutation action is contained in all their kernels.
This criterion is stable under transport of the base point, extending a
cover and passing down a map surjective on fundamental groups.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing

namespace AlgebraicGeometry.FiniteEtaleOver

variable {X S : Scheme.{u}}

/-- The kernel of the action on the geometric fibre of `V` at `x` acts trivially
in every finite abelian quotient annihilated by `n`. -/
def DetectsAbelianQuotients [ConnectedSpace X] (V : FiniteEtaleOver X)
    (x : GeometricPoint X) (n : ℕ) : Prop :=
  ∀ σ : EtaleFundamentalGroup X x,
    (∀ z : finiteEtaleFiber x V, (σ.asIso.app V).hom z = z) →
    ∀ (A : Type u) [CommGroup A] [Finite A] [TopologicalSpace A] [DiscreteTopology A],
      (∀ a : A, a ^ n = 1) → ∀ χ : EtaleFundamentalGroup X x →ₜ* A, χ σ = 1

namespace DetectsAbelianQuotients

section Transport

variable [ConnectedSpace X] {x : GeometricPoint X} {n : ℕ} {V W : FiniteEtaleOver X}

/-- Detection persists under embedding a cover into a larger one. -/
theorem of_mono (hV : DetectsAbelianQuotients V x n) (j : V ⟶ W) [Mono j.left] :
    DetectsAbelianQuotients W x n := by
  intro σ hσ
  apply hV σ
  intro z
  have hn := congrArg (fun g ↦ g z) (NatTrans.naturality σ.asIso.hom j)
  change (σ.asIso.app W).hom ((finiteEtaleFiberFunctor x).map j z) =
    (finiteEtaleFiberFunctor x).map j ((σ.asIso.app V).hom z) at hn
  rw [hσ] at hn
  apply Subtype.ext
  apply (cancel_mono j.left).mp
  exact congrArg Subtype.val hn.symm

private theorem fixes_baseChange_iff [ConnectedSpace S] (p : X ⟶ S)
    (U : FiniteEtaleOver S) (σ : EtaleFundamentalGroup X x) :
    (∀ z : finiteEtaleFiber x ((finiteEtaleBaseChange p).obj U),
      (σ.asIso.app _).hom z = z) ↔
    ∀ z : finiteEtaleFiber (x.map p) U,
      ((etaleFundamentalGroupMap p x σ).asIso.app U).hom z = z := by
  constructor
  · intro h z
    obtain ⟨w, rfl⟩ := (finiteEtaleFiberProjectionEquiv p x U).surjective z
    exact (etaleFundamentalGroupMap_finiteEtaleFiberProjection p x U σ w).symm.trans
      (congrArg (finiteEtaleFiberProjection p x U) (h w))
  intro h z
  apply (finiteEtaleFiberProjectionEquiv p x U).injective
  exact (etaleFundamentalGroupMap_finiteEtaleFiberProjection p x U σ z).trans (h _)

/-- Transport detection along a morphism surjecting on fundamental groups. -/
theorem of_surjective [ConnectedSpace S] (p : X ⟶ S) {U : FiniteEtaleOver S}
    (h : DetectsAbelianQuotients ((finiteEtaleBaseChange p).obj U) x n)
    (hp : Function.Surjective (etaleFundamentalGroupMap p x)) :
    DetectsAbelianQuotients U (x.map p) n := by
  intro σ hσ A _ _ _ _ hA χ
  obtain ⟨τ, rfl⟩ := hp σ
  exact h τ ((fixes_baseChange_iff p U τ).mpr hσ) A hA
    (χ.comp (etaleFundamentalGroupMap p x))

/-- Action on the pullback by a composite agrees with the action on the
intermediate base change. -/
theorem fixes_comp_iff {T : Scheme.{u}} [ConnectedSpace T] (i : X ⟶ T) (g : T ⟶ S)
    (f : X ⟶ S) (hf : f = i ≫ g) (U : FiniteEtaleOver S)
    (σ : EtaleFundamentalGroup X x) :
    (∀ z : finiteEtaleFiber x ((finiteEtaleBaseChange f).obj U),
      (σ.asIso.app _).hom z = z) ↔
    ∀ z : finiteEtaleFiber (x.map i) ((finiteEtaleBaseChange g).obj U),
      ((etaleFundamentalGroupMap i x σ).asIso.app _).hom z = z := by
  let e := (finiteEtaleBaseChangeComp i g f hf).app U
  rw [← fixes_baseChange_iff]
  constructor
  · intro h z
    obtain ⟨w, rfl⟩ := (ConcreteCategory.bijective_of_isIso
      ((finiteEtaleFiberFunctor x).map e.hom)).surjective z
    have hn := congrArg (fun a ↦ a w) (NatTrans.naturality σ.asIso.hom e.hom)
    exact hn.trans (congrArg ((finiteEtaleFiberFunctor x).map e.hom) (h w))
  intro h z
  apply (ConcreteCategory.bijective_of_isIso ((finiteEtaleFiberFunctor x).map e.hom)).injective
  have hn := congrArg (fun a ↦ a z) (NatTrans.naturality σ.asIso.hom e.hom)
  exact hn.symm.trans (h _)

end Transport

end DetectsAbelianQuotients

end AlgebraicGeometry.FiniteEtaleOver
