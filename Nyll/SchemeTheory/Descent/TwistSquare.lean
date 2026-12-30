/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Descent.FrobeniusTwist
public import Mathlib.AlgebraicGeometry.Pullbacks

/-! # A rational point and its Frobenius twist on an affine scheme -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory FiniteField Algebra
open scoped TensorProduct

namespace AlgebraicGeometry.SemilinearDescent

variable {E L : Type u} [Field E] [Fintype E] [Field L] [Finite L] [Algebra E L]

local notation "F" => frobeniusAlgEquivOfAlgebraic E L

/-- The two pullback squares record the identification over the splitting
field. The endomorphism of the common cover lies over Frobenius on the
field, the chosen automorphism on the original scheme, and the identity
on its twist. -/
structure Twist (L : Type u) [Field L] [Finite L] [Algebra E L] {X Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of E)) (j : Y ⟶ X) (s : Y ⟶ Y) (x : Spec (.of E) ⟶ Y) where
  /-- Twisted form. -/
  T : Scheme.{u}
  /-- Common scalar extension. -/
  C : Scheme.{u}
  /-- Structure map of the twist. -/
  q : T ⟶ Spec (.of E)
  /-- Invariant morphism on the twist. -/
  i : T ⟶ X
  /-- Structure map over the splitting field. -/
  r : C ⟶ Spec (.of L)
  /-- Projection to the original scheme. -/
  a : C ⟶ Y
  /-- Projection to the twisted scheme. -/
  b : C ⟶ T
  /-- Semilinear action on the common cover. -/
  h : C ⟶ C
  /-- Descended rational point. -/
  y : Spec (.of E) ⟶ T
  /-- The cover is the scalar extension of the original scheme. -/
  src : IsPullback r a (Spec.algebraMap E L) p
  /-- The same cover is the scalar extension of the twist. -/
  tgt : IsPullback r b (Spec.algebraMap E L) q
  /-- The invariant morphisms agree on the cover. -/
  over : a ≫ j = b ≫ i
  /-- The action induces Frobenius on the splitting field. -/
  frob : h ≫ r = r ≫ Spec.map (CommRingCat.ofHom
    (frobeniusAlgEquivOfAlgebraic E L).toRingHom)
  /-- The action lifts the given automorphism. -/
  act : h ≫ a = a ≫ s
  /-- The twist is fixed by the action. -/
  inv : h ≫ b = b
  /-- The descended point is rational. -/
  rational : y ≫ q = 𝟙 _
  /-- The image of the point is unchanged. -/
  image : y ≫ i = x ≫ j

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra E A]
    (d : Gal(L/E) →* (A ≃ₐ[E] A)) (j : R →+* A)
    (hj : ∀ a, d (frobeniusAlgEquivOfAlgebraic E L) (j a) = j a)
    (x : A →ₐ[E] E) (hx : ∀ a, x (d (frobeniusAlgEquivOfAlgebraic E L) a) = x a)

local notation "B" => fixed (diagonal d)
local notation "C" => L ⊗[E] A
local notation "specOf" t:max => Spec.map (CommRingCat.ofHom t)

include hj hx in
/-- Descent in affine coordinates, including the invariant morphism and
a chosen fixed rational point. -/
theorem nonempty_twist_spec :
    Nonempty (Twist L (Spec.algebraMap E A) (specOf j)
      (specOf (d F).toRingHom) (specOf x.toRingHom)) := by
  have := twist_isPushout d
  obtain ⟨y, hy⟩ := exists_twist_point_frob d x hx
  let a := (Algebra.TensorProduct.includeRight : A →ₐ[E] C).toRingHom
  let b := algebraMap B C
  let v := twistMap d j hj
  let h := (diagonal d F).toRingHom
  refine ⟨⟨Spec (.of B), Spec (.of C), Spec.algebraMap E B, specOf v,
    Spec.algebraMap L C, specOf a, specOf b, specOf h, specOf y.toRingHom,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_tensorProduct E L A)
  · exact isPullback_SpecMap_of_isPushout _ _ _ _
      (CommRingCat.isPushout_of_isPushout E L B C)
  · rw [← Spec.map_comp, ← Spec.map_comp]
    rfl
  · rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext l
    exact diagonal_scalars d F l
  · rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext t
    change diagonal d F ((1 : L) ⊗ₜ[E] t) = (1 : L) ⊗ₜ[E] d F t
    rw [diagonal_tmul, map_one]
  · rw [← Spec.map_comp]
    congr 1
    ext t
    exact t.property F
  · rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext t
    exact y.commutes t
  · rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext t
    change y (v t) = x (j t)
    apply (algebraMap E L).injective
    rw [hy]
    change (AlgHom.liftEquiv E L A L ((Algebra.ofId E L).comp x)) ((1 : L) ⊗ₜ[E] j t) = _
    rw [AlgHom.liftEquiv_tmul, one_smul]
    rfl

end AlgebraicGeometry.SemilinearDescent
