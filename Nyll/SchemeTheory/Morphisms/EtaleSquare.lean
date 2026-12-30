/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-! # Squares inducing an étale map to the fibre product -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

variable {A B X Y S T V D : Scheme.{u}}

/-- The induced map to the base change of the right hand arrow is étale.
The map of bases itself may be inseparable. -/
def EtaleSquare (e : V ⟶ A) (q : V ⟶ B) (p : A ⟶ S) (b : B ⟶ S) : Prop :=
  ∃ (Z : Scheme.{u}) (a : Z ⟶ A) (g : Z ⟶ B) (t : V ⟶ Z),
    IsPullback a g p b ∧ Etale t ∧ t ≫ a = e ∧ t ≫ g = q

namespace EtaleSquare

variable {e : V ⟶ A} {q : V ⟶ B} {p : A ⟶ S} {b : B ⟶ S}

theorem of_isPullback (sq : IsPullback e q p b) : EtaleSquare e q p b :=
  ⟨V, e, q, 𝟙 _, sq, inferInstance, Category.id_comp _, Category.id_comp _⟩

theorem of_etale [Etale e] [Etale b] (h : e ≫ p = q ≫ b) : EtaleSquare e q p b := by
  let t := pullback.lift e q h
  have he : t ≫ pullback.fst p b = e := pullback.lift_fst _ _ _
  have : Etale (t ≫ pullback.fst p b) := by rw [he]; infer_instance
  exact ⟨_, _, _, t, .of_hasPullback p b, Etale.of_comp t (pullback.fst p b), he,
    pullback.lift_snd _ _ _⟩

theorem w (h : EtaleSquare e q p b) : e ≫ p = q ≫ b := by
  obtain ⟨Z, a, g, t, sq, _, rfl, rfl⟩ := h
  rw [Category.assoc, sq.w, Category.assoc]

/-- On any base change, in particular on field-valued fibres, the
comparison map between the pullbacks is étale. -/
theorem etale_map (h : EtaleSquare e q p b) {i : X ⟶ V} {u : X ⟶ T} {r : T ⟶ B}
    {a : Y ⟶ A} {v : Y ⟶ T} (sx : IsPullback i u q r) (sy : IsPullback a v p (r ≫ b))
    (l : X ⟶ Y) (ha : l ≫ a = i ≫ e) (hv : l ≫ v = u) : Etale l := by
  obtain ⟨Z, m, g, t, sq, _, rfl, rfl⟩ := h
  have sk := sy.of_right' sq
  have hl : l ≫ sq.lift a (v ≫ r) (by rw [sy.w, Category.assoc]) = i ≫ t := by
    apply sq.hom_ext
    · rw [Category.assoc, sq.lift_fst, ha, Category.assoc]
    · rw [Category.assoc, sq.lift_snd, ← Category.assoc, hv, Category.assoc, sx.w]
  have h' : IsPullback i (l ≫ v) (t ≫ g) r := by rw [hv]; exact sx
  exact MorphismProperty.of_isPullback (P := @Etale) (h'.of_bot hl.symm sk) inferInstance

/-- Pasting two squares preserves the relative étaleness. -/
theorem paste {m : D ⟶ V} {d : D ⟶ T} {r : T ⟶ B}
    (h₁ : EtaleSquare m d q r) (h₂ : EtaleSquare e q p b) :
    EtaleSquare (m ≫ e) d p (r ≫ b) := by
  obtain ⟨Z, i, g, t, sq, _, rfl, rfl⟩ := h₁
  have he : (i ≫ e) ≫ p = g ≫ r ≫ b := by rw [Category.assoc, h₂.w, ← Category.assoc, sq.w,
    Category.assoc]
  let l := pullback.lift (i ≫ e) g he
  have ha : l ≫ pullback.fst p (r ≫ b) = i ≫ e := pullback.lift_fst _ _ _
  have hv : l ≫ pullback.snd p (r ≫ b) = g := pullback.lift_snd _ _ _
  have := h₂.etale_map sq (.of_hasPullback _ _) l ha hv
  exact ⟨_, _, _, t ≫ l, .of_hasPullback _ _, inferInstance, by rw [Category.assoc, ha,
    Category.assoc], by rw [Category.assoc, hv]⟩

end EtaleSquare
end AlgebraicGeometry
