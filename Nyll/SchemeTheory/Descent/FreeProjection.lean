/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Descent.FreeTwist
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Projection and geometric Frobenius on a free twist -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory FiniteField

namespace AlgebraicGeometry.SemilinearDescent

namespace FreeTwist

variable {E L : Type u} [Field E] [Fintype E] [Field L] [Finite L] [Algebra E L]
    {X Y : Scheme.{u}} {s : Y ⟶ Y} {x : Spec (.of E) ⟶ Y} (D : FreeTwist L s x)

local notation "F" => frobeniusAlgEquivOfAlgebraic E L
local notation "A" => FixedPoints.subring D.S Gal(L/E)
local notation "q" => Spec.algebraMap A D.S

theorem act_pow (n : ℕ) :
    specAction D.S (F ^ n) ≫ D.a = D.a ≫ (End.of s ^ n).asHom := by
  induction n with
  | zero => rw [pow_zero, pow_zero, specAction_one]; simp only [Category.id_comp, End.one_asHom,
      Category.comp_id]
  | succ n ih =>
    rw [pow_succ', pow_succ, specAction_mul, End.mul_asHom, Category.assoc, ih,
      ← Category.assoc, D.act, Category.assoc]

/-- The invariant morphism and the lift give a commutative diagram,
including the specified rational point on the quotient. -/
theorem exists_projection [IsAffine X] (j : Y ⟶ X) (hj : s ≫ j = j) :
    ∃ i : Spec (.of A) ⟶ X, q ≫ i = D.a ≫ j ∧ D.c ≫ i = x ≫ j := by
  have h (g : Gal(L/E)) : specAction D.S g ≫ D.a ≫ j = D.a ≫ j := by
    obtain ⟨n, rfl⟩ := (bijective_frobeniusAlgEquivOfAlgebraic_pow E L).surjective g
    rw [← Category.assoc, D.act_pow, Category.assoc]
    suffices ∀ m : ℕ, (End.of s ^ m).asHom ≫ j = j by rw [this]
    intro m
    induction m with
    | zero => rw [pow_zero]; exact Category.id_comp _
    | succ m ih =>
      rw [pow_succ, End.mul_asHom, Category.assoc, ih]
      exact hj
  obtain ⟨i, hi⟩ := exists_quotient_map (D.a ≫ j) h
  refine ⟨i, hi, ?_⟩
  have : Epi (Spec.algebraMap E L) := Flat.epi_of_flat_of_surjective _
  apply (cancel_epi (Spec.algebraMap E L)).mp
  rw [← Category.assoc, ← D.rational, Category.assoc, hi, ← Category.assoc,
    D.image, Category.assoc]

/-- The point on the quotient lifts over an algebraic closure with
Frobenius equal to the specified generator. -/
theorem exists_frobenius_lift :
    ∃ a : Spec (.of (AlgebraicClosure E)) ⟶ Spec (.of D.S),
      a ≫ q = Spec.algebraMap E (AlgebraicClosure E) ≫ D.c ∧
      specAction (AlgebraicClosure E) (frobeniusAlgEquivOfAlgebraic E (AlgebraicClosure E)) ≫ a =
        a ≫ specAction D.S F := by
  let K := AlgebraicClosure E
  let u : L →ₐ[E] K := IsAlgClosed.lift
  let w := Spec.map (CommRingCat.ofHom u.toRingHom)
  have hw : w ≫ Spec.algebraMap E L = Spec.algebraMap E K := by
    rw [← Spec.map_comp]
    congr 1
    exact CommRingCat.hom_ext (RingHom.ext fun r ↦ u.commutes r)
  let τ := frobeniusAlgEquivOfAlgebraic E K
  have ht : specAction K τ ≫ w = w ≫ specAction L F := by
    unfold specAction w
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    refine RingHom.ext fun a ↦ ?_
    change u a ^ Fintype.card E = u (a ^ Fintype.card E)
    exact (map_pow u a _).symm
  refine ⟨w ≫ D.b, ?_, ?_⟩
  · rw [Category.assoc, D.rational, ← Category.assoc, hw]
  · rw [← Category.assoc, ht, Category.assoc, D.frob, Category.assoc]

end FreeTwist

end AlgebraicGeometry.SemilinearDescent
