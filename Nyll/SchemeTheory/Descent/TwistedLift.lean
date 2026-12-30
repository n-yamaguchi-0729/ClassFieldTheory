/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Descent.TwistSquare
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Lifting field points of a twist with prescribed Frobenius -/

public section

universe u

open CategoryTheory FiniteField

namespace AlgebraicGeometry.SemilinearDescent

variable {E L : Type u} [Field E] [Fintype E] [Field L] [Finite L] [Algebra E L]
    {X Y : Scheme.{u}} {p : Y ⟶ Spec (.of E)} {j : Y ⟶ X} {s : Y ⟶ Y}
    {x : Spec (.of E) ⟶ Y} (D : Twist L p j s x)

/-- Commuting squares for the iterates in a twist. -/
theorem Twist.iterate (n : ℕ) :
    let σ := frobeniusAlgEquivOfAlgebraic E L
    (End.of D.h ^ n).asHom ≫ D.r = D.r ≫ Spec.map (CommRingCat.ofHom (σ ^ n).toRingHom) ∧
    (End.of D.h ^ n).asHom ≫ D.a = D.a ≫ (End.of s ^ n).asHom ∧
    (End.of D.h ^ n).asHom ≫ D.b = D.b := by
  intro σ
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, pow_zero]
    change 𝟙 _ ≫ D.r = D.r ≫ Spec.map (𝟙 _) ∧ _ ∧ _
    simp only [Category.id_comp, Spec.map_id, Category.comp_id, End.one_asHom, and_self]
  | succ n ih =>
    obtain ⟨hr, ha, hb⟩ := ih
    rw [pow_succ' σ, pow_succ, pow_succ]
    change (D.h ≫ (End.of D.h ^ n).asHom) ≫ D.r = _ ∧
      (D.h ≫ (End.of D.h ^ n).asHom) ≫ D.a = D.a ≫ s ≫ (End.of s ^ n).asHom ∧
      (D.h ≫ (End.of D.h ^ n).asHom) ≫ D.b = D.b
    refine ⟨?_, ?_, ?_⟩
    · rw [Category.assoc, hr, ← Category.assoc D.h, D.frob, Category.assoc, ← Spec.map_comp]
      rfl
    · rw [Category.assoc, ha, ← Category.assoc D.h, D.act, Category.assoc]
    · rw [Category.assoc, hb, D.inv]

variable {F K : Type u} [Field F] [Fintype F] [Algebra E F] [Field K]
    [Algebra F K] [Algebra.IsAlgebraic F K] [IsAlgClosed K]


/-- A point of relative degree n gives a lift on which arithmetic
Frobenius acts by the nth power of the descent automorphism. -/
theorem Twist.exists_lift (K : Type u) [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    [IsAlgClosed K] (v : Spec (.of F) ⟶ D.T) (hv : v ≫ D.q = Spec.algebraMap E F) :
    ∃ z : Spec (.of K) ⟶ Y, z ≫ j = Spec.algebraMap F K ≫ v ≫ D.i ∧
      Spec.map (CommRingCat.ofHom (frobeniusAlgEquivOfAlgebraic F K).toRingHom) ≫ z =
        z ≫ (End.of s ^ Module.finrank E F).asHom := by
  let : Algebra E K := (algebraMap F K).comp (algebraMap E F) |>.toAlgebra
  let u : L →ₐ[E] K := IsAlgClosed.lift
  let w := Spec.map (CommRingCat.ofHom u.toRingHom)
  have hw : w ≫ Spec.algebraMap E L = Spec.algebraMap F K ≫ v ≫ D.q := by
    rw [hv, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext a
    exact u.commutes a
  let b := D.tgt.lift w (Spec.algebraMap F K ≫ v) (by rwa [Category.assoc])
  have hr : b ≫ D.r = w := D.tgt.lift_fst _ _ _
  have hb : b ≫ D.b = Spec.algebraMap F K ≫ v := D.tgt.lift_snd _ _ _
  let n := Module.finrank E F
  let τ := frobeniusAlgEquivOfAlgebraic F K
  let t := Spec.map (CommRingCat.ofHom τ.toRingHom)
  obtain ⟨h₁, h₂, h₃⟩ := D.iterate n
  have ht : t ≫ b = b ≫ (End.of D.h ^ n).asHom := by
    apply D.tgt.hom_ext
    · rw [Category.assoc, hr, Category.assoc, h₁, ← Category.assoc b, hr, ← Spec.map_comp,
        ← Spec.map_comp]
      congr 1
      ext a
      change u a ^ Fintype.card F = u ((frobeniusAlgEquivOfAlgebraic E L ^ n) a)
      rw [AlgEquiv.coe_pow, coe_frobeniusAlgEquivOfAlgebraic_iterate, map_pow,
        Module.card_eq_pow_finrank (K := E)]
    · rw [Category.assoc, hb, Category.assoc, h₃, hb, ← Category.assoc t]
      have h : t ≫ Spec.algebraMap F K = Spec.algebraMap F K := by
        rw [← Spec.map_comp]
        congr 1
        ext a
        exact τ.commutes a
      rw [h]
  refine ⟨b ≫ D.a, ?_, ?_⟩
  · rw [Category.assoc, D.over, ← Category.assoc b, hb, Category.assoc]
  · rw [← Category.assoc, ht, Category.assoc, h₂, Category.assoc]

end AlgebraicGeometry.SemilinearDescent
