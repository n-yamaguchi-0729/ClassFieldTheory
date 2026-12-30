/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.ProperCurveReduction

/-! # Smooth open families over a finite field -/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {k : Type u} [Field k] [Fintype k] {W : Scheme.{u}} [IsIntegral W] [IsAffine W]
    (p : W ⟶ Spec (.of k))

/-- An affine smooth variety is tested by an open in a proper smooth
curve family. The open obtained after normalization is related to the
original variety by an actual morphism, and the comparison on a dense
open only involves a power of the finite-field Frobenius. -/
theorem exists_open_curve_reduction (n : ℕ) [SmoothOfRelativeDimension (n + 1) p] :
    ∃ (E A Y B : Scheme.{u}) (e : E ⟶ W) (v : E ⟶ A) (j : A ⟶ Y) (f : Y ⟶ B)
      (r : B ⟶ Spec (.of k)) (a : A ⟶ W) (m : ℕ),
      IsIntegral E ∧ IsOpenImmersion e ∧ IsIntegral A ∧ IsOpenImmersion j ∧ QuasiCompact j ∧
      IsIntegral Y ∧ IsIntegral B ∧ IsAffine B ∧ IsProper f ∧
      SmoothOfRelativeDimension 1 f ∧ SmoothOfRelativeDimension n r ∧
      a ≫ p = j ≫ f ≫ r ∧ v ≫ a = e ≫ p.frobeniusPower m := by
  have : Smooth p := SmoothOfRelativeDimension.smooth (n + 1) p
  let id := 𝟙 (Spec (.of k))
  obtain ⟨D, d, i, _, _, _, _, _, hi, _⟩ :=
    exists_integral_compactification_over id id p p rfl
  obtain ⟨E, Y, B, e, v, f, r, b, m, _, _, _, _, _, _, _, _, hb, hv⟩ :=
    exists_proper_curve_reduction id d id p i (hi.trans (Category.comp_id _).symm) n
  have hp : id.frobeniusPower m = id := by
    simpa only [id, Category.comp_id] using id.frobeniusPower_over m
  have hb' : b ≫ d = f ≫ r := by rw [hb, hp]; simp only [id, Category.comp_id]
  have hv' : v ≫ b = (e ≫ p.frobeniusPower m) ≫ i := by
    rw [hv, show p ≫ id = p from Category.comp_id _, Category.assoc]
  let t := pullback.lift v (e ≫ p.frobeniusPower m) hv'
  let j := pullback.fst b i
  let a := pullback.snd b i
  have : Nonempty ↥(pullback b i) := Nonempty.map t inferInstance
  refine ⟨E, pullback b i, Y, B, e, t, j, f, r, a, m, inferInstance, inferInstance,
    isIntegral_of_isOpenImmersion j, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, ?_,
    pullback.lift_snd _ _ _⟩
  rw [← hi, ← Category.assoc, ← pullback.condition, Category.assoc, hb']

end AlgebraicGeometry
