/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.FiniteFields.OpenTwist
public import Mathlib.Algebra.Field.ULift
public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Frobenius actions on fibres of open curves -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.WeilBound Stacks.EtaleCohomology Stacks.Drinfeld

namespace AlgebraicCurve

/-- If a twisted Frobenius fixes a point above a scheme, its projection
descends to the corresponding finite field. -/
theorem exists_descent_of_twisted_point
    {k Ω : Type u} [Field k] [Fintype k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
    {X Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (i : X ⟶ Y) (σ : X ⟶ X) (hi : σ ≫ i = i)
    (p : ℕ) [Fact p.Prime] [CharP k p] [CharP Ω p] (e : ℕ) (hq : Fintype.card k = p ^ e)
    (d : ℕ) (hd : 0 < d) (z : Spec (.of Ω) ⟶ X) (hz : z ≫ i ≫ f = baseMap k Ω)
    (ht : z ≫ σ = Spec.map (CommRingCat.ofHom (iterateFrobenius Ω p (e * d))) ≫ z) :
    ∃ (E : Type u) (_ : Field E) (_ : Fintype E) (_ : Algebra k E) (_ : Algebra E Ω)
      (_ : IsScalarTower k E Ω) (_ : IsAlgClosure E Ω) (y : Spec (.of E) ⟶ Y),
      Module.finrank k E = d ∧ y ≫ f = baseMap k E ∧ z ≫ i = baseMap E Ω ≫ y ∧
      z ≫ σ = Spec.map (CommRingCat.ofHom
        (FiniteField.frobeniusAlgEquivOfAlgebraic E Ω).toRingHom) ≫ z := by
  have : NeZero d := ⟨hd.ne'⟩
  have : IsAlgClosed Ω := IsAlgClosure.isAlgClosed k
  let E := ULift.{u} (FiniteField.Extension k p d)
  let : Fintype E := Fintype.ofFinite E
  have hE : Module.finrank k E = d := by
    unfold E
    rw [finrank_ulift, FiniteField.finrank_extension]
  let t : fieldValuedPoints f Ω := ⟨z ≫ i, by rw [Category.assoc]; exact hz⟩
  have hfix : t.val = Spec.map (CommRingCat.ofHom (iterateFrobenius Ω p (e * d))) ≫ t.val := by
    change z ≫ i = _ ≫ z ≫ i
    rw [← Category.assoc, ← ht, Category.assoc, hi]
  obtain ⟨y, hy⟩ := (fixedIterateFrobeniusEquiv Ω f p e hq E d hE).surjective ⟨t, hfix⟩
  let j : E →ₐ[k] Ω := IsAlgClosed.lift
  let : Algebra E Ω := j.toAlgebra
  have : IsScalarTower k E Ω := IsScalarTower.of_algebraMap_eq fun a ↦ (j.commutes a).symm
  have : IsAlgClosure E Ω := ⟨inferInstance, Algebra.IsAlgebraic.tower_top (K := k) E⟩
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, y.val, hE, y.property, ?_, ?_⟩
  · exact (congrArg (fun w ↦ w.val.val) hy).symm
  · have hc : Fintype.card E = p ^ (e * d) := by
      rw [Module.card_eq_pow_finrank (K := k), hE, hq, ← pow_mul]
    have he : (FiniteField.frobeniusAlgEquivOfAlgebraic E Ω).toRingHom =
        iterateFrobenius Ω p (e * d) := by
      ext a
      change a ^ Fintype.card E = _
      rw [hc, iterateFrobenius_def]
    rw [he, ht]

/-- A finite order deck transformation of an integral smooth curve,
possibly affine, is the action of arithmetic Frobenius at a lift of a
finite-field-valued point of the base. -/
theorem exists_frobenius_lift
    {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}} [IsIntegral X]
    (f : Y ⟶ Spec (.of k)) (i : X ⟶ Y)
    [IsSeparated (i ≫ f)] [QuasiCompact (i ≫ f)] [SmoothOfRelativeDimension 1 (i ≫ f)]
    (σ : X ≅ X) (hi : σ.hom ≫ i = i)
    {n : ℕ} (hn : 0 < n) (hσn : compPow σ.hom n = 𝟙 X) :
    ∃ (E Ω : Type u) (_ : Field E) (_ : Fintype E) (_ : Field Ω)
      (_ : Algebra k E) (_ : Algebra E Ω) (_ : IsAlgClosure E Ω)
      (y : Spec (.of E) ⟶ Y) (z : Spec (.of Ω) ⟶ X),
      y ≫ f = baseMap k E ∧ z ≫ i = baseMap E Ω ≫ y ∧
      z ≫ σ.hom = Spec.map (CommRingCat.ofHom
        (FiniteField.frobeniusAlgEquivOfAlgebraic E Ω).toRingHom) ≫ z := by
  let : Fintype k := Fintype.ofFinite k
  obtain ⟨p, hp⟩ := CharP.exists k
  have : Fact p.Prime := ⟨CharP.char_is_prime k p⟩
  obtain ⟨e, _, he⟩ := FiniteField.card k p
  obtain ⟨Ω, _, _, _, _, d, hd, z, hz, ht⟩ :=
    exists_twisted_point (i ≫ f) p e he σ (by rw [← Category.assoc, hi]) hn hσn
  obtain ⟨E, _, _, _, _, _, _, y, _, hy, hzi, hσ⟩ :=
    exists_descent_of_twisted_point f i σ.hom hi p e he d hd z hz ht
  exact ⟨E, Ω, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, y, z, hy, hzi, hσ⟩

end AlgebraicCurve
