/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TwistSpecialization

/-! # Specialization of a deck character at a fixed point -/

public section

universe u v

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry SemilinearDescent

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {X Y Z : Scheme.{u}}

theorem intertwine_pow (g : Z ⟶ Y) {s : Y ⟶ Y} {r : Z ⟶ Z}
    (h : r ≫ g = g ≫ s) (n : ℕ) :
    (End.of r ^ n).asHom ≫ g = g ≫ (End.of s ^ n).asHom := by
  induction n with
  | zero => simp only [pow_zero, End.one_asHom, Category.id_comp, Category.comp_id]
  | succ n ih =>
    rw [pow_succ, pow_succ, End.mul_asHom, End.mul_asHom, Category.assoc, ih,
      ← Category.assoc r, h, Category.assoc]

variable {k E : Type u} [Field k] [Finite k] [Field E] [Finite E]
    {p : X ⟶ Spec (.of k)} [LocallyOfFiniteType p] [IsSeparated p]
    {T : Type v} [AddCommGroup T] {φ : Classes p →+ T} {j : Y ⟶ X} {s : Y ⟶ Y}
    {U : X.Opens} {t : T}

/-- Frobenius values pull back under any equivariant morphism. -/
theorem LiftValues.comp (he : LiftValues p φ U j s t)
    (g : Z ⟶ Y) {r : Z ⟶ Z} (h : r ≫ g = g ≫ s) :
    LiftValues p φ U (g ≫ j) r t := by
  intro F _ _ v hv n a ha hh
  apply he v hv n (a ≫ g) (by rw [Category.assoc, ha])
  rw [← Category.assoc, hh, Category.assoc, intertwine_pow g h, Category.assoc]

variable (p) [IsAffine X] [QuasiCompact p] [IsAffine Y] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (φ : Classes p →+ T) (hφ : Continuous φ)
    (j : Y ⟶ X) [Smooth (j ≫ p)]

include ht hφ in
/-- At a fixed point over any finite extension the value on the base
is the prescribed deck value. The Frobenius action is only required over
a dense open away from the point. -/
theorem value_of_fixed_point (U : X.Opens) (hu : Dense (j ⁻¹' (U : Set X)))
    (t : T) (he : LiftValues p φ U j s t) (n : ℕ) (hn : 0 < n)
    (hs : End.of s ^ n = 1) (hsj : s ≫ j = j) (x : Spec (.of E) ⟶ Y)
    (hsx : x ≫ s = x) : φ (fieldClass p (x ≫ j)) = t := by
  let : Algebra k E := (Spec.preimage (x ≫ j ≫ p)).hom.toAlgebra
  let e := Spec.algebraMap k E
  have hx : e = x ≫ j ≫ p := Spec.map_preimage _
  have : Etale e := etale_constants k E
  have : IsFinite e := finite_constants k E
  let q := pullback.fst e (j ≫ p)
  let g := pullback.snd e (j ≫ p)
  have : Etale g := by unfold g; infer_instance
  have : IsFinite g := by unfold g; infer_instance
  have : Smooth q := by unfold q; infer_instance
  have := isAffine_of_isAffineHom g
  have hw : q ≫ e = g ≫ j ≫ p := pullback.condition
  let a := pullback.lift (𝟙 _) x ((Category.id_comp e).trans hx)
  have haq : a ≫ q = 𝟙 _ := pullback.lift_fst _ _ _
  have hag : a ≫ g = x := pullback.lift_snd _ _ _
  let b := pullback.lift q (g ≫ s) (hw.trans (by rw [Category.assoc, ← Category.assoc s, hsj]))
  have hbq : b ≫ q = q := pullback.lift_fst _ _ _
  have hbg : b ≫ g = g ≫ s := pullback.lift_snd _ _ _
  have hb : End.of b ^ n = 1 := by
    apply End.ext
    apply pullback.hom_ext
    · have h := intertwine_pow q (hbq.trans (Category.comp_id q).symm) n
      rw [show End.of (𝟙 _) = 1 from rfl, one_pow] at h
      exact h.trans (by simp only [End.one_asHom, Category.comp_id, Category.id_comp, q])
    · rw [intertwine_pow g hbg, hs]
      simp only [End.one_asHom, Category.comp_id, Category.id_comp, g]
  have : IsIso b := (CategoryTheory.isUnit_iff_isIso (End.of b)).mp (IsUnit.of_pow_eq_one hb hn.ne')
  have hba : a ≫ b = a := by
    apply pullback.hom_ext
    · rw [Category.assoc, hbq]
    · rw [Category.assoc, hbg, ← Category.assoc a, hag, hsx]
  rw [← hag, Category.assoc]
  exact value_of_periodic p ht φ hφ q (g ≫ j) ((Category.assoc _ _ _).trans hw.symm)
    U (hu.preimage g.isOpenMap) t (he.comp g hbg) n hn hb hbq
      (by rw [← Category.assoc, hbg, Category.assoc, hsj]) haq hba

end HigherDimensionalClassFieldTheory.Wiesend
