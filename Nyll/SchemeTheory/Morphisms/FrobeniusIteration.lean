/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.FiniteFieldFrobeniusFixedScheme

/-! # Powers of Frobenius for schemes with a given finite-field structure map -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme.Hom

variable {k : Type u} [Field k] [Fintype k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) (q : Y ⟶ Spec (.of k))

/-- The power of Frobenius on the source of the structure morphism. -/
def frobeniusPower (n : ℕ) : X ⟶ X :=
  let : X.Over (Spec (.of k)) := ⟨p⟩
  (End.of (X.finiteFieldFrobenius k) ^ n).asHom

theorem frobeniusPower_over (n : ℕ) : p.frobeniusPower n ≫ p = p := by
  let : X.Over (Spec (.of k)) := ⟨p⟩
  change (End.of (X.finiteFieldFrobenius k) ^ n).asHom ≫ (X ↘ Spec (.of k)) = _
  induction n with
  | zero => exact Category.id_comp _
  | succ n ih =>
      rw [pow_succ', End.mul_asHom, Category.assoc, finiteFieldFrobenius_comp_over, ih]

theorem frobeniusPower_apply (n : ℕ) (x : X) : p.frobeniusPower n x = x := by
  let : X.Over (Spec (.of k)) := ⟨p⟩
  change (End.of (X.finiteFieldFrobenius k) ^ n).asHom x = x
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [pow_succ', End.mul_asHom]
      exact ih

/-- Naturality holds even when the morphism need not preserve the
chosen presentations of the finite field in the rings of sections. -/
theorem frobeniusPower_naturality (i : X ⟶ Y) (n : ℕ) :
    p.frobeniusPower n ≫ i = i ≫ q.frobeniusPower n := by
  let : X.Over (Spec (.of k)) := ⟨p⟩
  let : Y.Over (Spec (.of k)) := ⟨q⟩
  change (End.of (X.finiteFieldFrobenius k) ^ n).asHom ≫ i =
    i ≫ (End.of (Y.finiteFieldFrobenius k) ^ n).asHom
  induction n with
  | zero => simp only [pow_zero, End.one_asHom, Category.id_comp, Category.comp_id]
  | succ n ih =>
      rw [pow_succ', End.mul_asHom, Category.assoc,
        Scheme.finiteFieldFrobenius_naturality, ← Category.assoc, ih,
        Category.assoc, pow_succ', End.mul_asHom]

theorem frobeniusPower_add (m n : ℕ) :
    p.frobeniusPower (m + n) = p.frobeniusPower m ≫ p.frobeniusPower n := by
  let : X.Over (Spec (.of k)) := ⟨p⟩
  change (End.of (X.finiteFieldFrobenius k) ^ (m + n)).asHom = _
  rw [Nat.add_comm, pow_add, End.mul_asHom]
  rfl

theorem frobeniusPower_spec (A : Type u) [CommRing A] [Algebra k A]
    (b : Spec (.of A) ⟶ Spec (.of k)) (n : ℕ) :
    b.frobeniusPower n =
      Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgHom k A ^ n).toRingHom) := by
  have h := frobeniusPower_naturality b (Spec.algebraMap k A) (𝟙 _) n
  rw [Category.id_comp, Category.comp_id] at h
  exact h.trans (finiteFieldFrobenius_pow_spec k A n)

end AlgebraicGeometry.Scheme.Hom
