/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.SectionRoot
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.RootExtraction

/-! # Simultaneous étale extraction of roots of units -/

public section

open CategoryTheory TopologicalSpace Polynomial

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} [IsAffine X] {n : ℕ}

private theorem exists_etale_unit_root [Nonempty X] (a : Γ(X, ⊤)ˣ)
    (hn : IsUnit (n : Γ(X, ⊤))) (hn0 : n ≠ 0) :
    ∃ (V : Scheme.{u}) (i : V ⟶ X), Etale i ∧ IsAffine V ∧ Nonempty V ∧
      ∃ v : Γ(V, ⊤), v ^ n = i.appTop a.val := by
  let B := AdjoinRoot (Polynomial.X ^ n - C a.val)
  let φ := CommRingCat.ofHom (algebraMap Γ(X, ⊤) B)
  have he : Etale (Spec.map φ) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr (Stacks.Kummer.etale_adjoinRoot_unit hn hn0 a))
  have hs : Surjective (Spec.map φ) := ⟨Stacks.Kummer.comap_surjective_adjoinRoot_unit hn0 a⟩
  let i := Spec.map φ ≫ inv X.toSpecΓ
  have : Surjective i := by unfold i; infer_instance
  have hne : Nonempty (Spec (.of B)) :=
    (show Function.Surjective i from i.surjective).nonempty
  refine ⟨_, i, by unfold i; infer_instance, inferInstance, hne,
    (Scheme.ΓSpecIso (.of B)).inv (AdjoinRoot.root (Polynomial.X ^ n - C a.val)), ?_⟩
  have hi : i.appTop = φ ≫ (Scheme.ΓSpecIso (.of B)).inv := by
    have hi : i ≫ X.toSpecΓ = Spec.map φ := by
        simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id, i]
    have ha := congrArg Scheme.Hom.appTop hi
    rw [comp_appTop, Scheme.toSpecΓ_appTop] at ha
    rw [Scheme.ΓSpecIso_inv_naturality, ← ha]
    exact ((Scheme.ΓSpecIso Γ(X, ⊤)).inv_hom_id_assoc i.appTop).symm
  rw [← map_pow, Stacks.Kummer.root_pow_eq_unit, hi]
  rfl

private theorem exists_etale_appLE_root [Nonempty X] (g : X ⟶ Y) {U : Y.Opens}
    (t : Γ(Y, U)) (h : ⊤ ≤ g ⁻¹ᵁ Y.basicOpen t)
    (hn : IsUnit (n : Γ(X, ⊤))) (hn0 : n ≠ 0) :
    ∃ (V : Scheme.{u}) (i : V ⟶ X), Etale i ∧ IsAffine V ∧ Nonempty V ∧
      HasSectionRoot (i ≫ g) t n := by
  have e : ⊤ ≤ g ⁻¹ᵁ U := fun _ hx => Y.basicOpen_le t (h hx)
  have hu : IsUnit (g.appLE U ⊤ e t) := by
    have hl := (Y.toRingedSpace.isUnit_res_basicOpen t).map (g.appLE _ ⊤ h).hom
    exact (ConcreteCategory.congr_hom
      (g.map_appLE h (homOfLE (Y.basicOpen_le t)).op) t) ▸ hl
  obtain ⟨V, i, he, ha, hv, v, hpow⟩ := exists_etale_unit_root hu.unit hn hn0
  refine ⟨V, i, he, ha, hv, fun x _ => e (show i x ∈ (⊤ : X.Opens) from trivial), v, ?_⟩
  have hi := appLE_comp_appLE i g U ⊤ (i ⁻¹ᵁ ⊤) e le_rfl
  rw [i.appLE_eq_app] at hi
  exact hpow.trans (ConcreteCategory.congr_hom hi t)
/-- Simultaneously extract roots of a finite list of regular functions
which are invertible on an affine test scheme. -/
theorem exists_etale_section_roots [Nonempty X] (g : X ⟶ Y)
    {ι : Type*} (I : Finset ι) (U : ι → Y.Opens) (t : ∀ a, Γ(Y, U a))
    (h : ∀ a, ⊤ ≤ g ⁻¹ᵁ Y.basicOpen (t a))
    (hn : IsUnit (n : Γ(X, ⊤))) (hn0 : n ≠ 0) :
    ∃ (V : Scheme.{u}) (i : V ⟶ X), Etale i ∧ IsAffine V ∧ Nonempty V ∧
      ∀ a ∈ I, HasSectionRoot (i ≫ g) (t a) n := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨X, 𝟙 _, inferInstance, inferInstance, inferInstance, by
      simp only [Finset.notMem_empty, Category.id_comp, IsEmpty.forall_iff, implies_true]⟩
  | insert a I _ ih =>
    obtain ⟨V, i, he, ha, hv, hi⟩ := ih
    have hu : IsUnit (n : Γ(V, ⊤)) := by simpa using hn.map i.appTop.hom
    obtain ⟨W, l, _, _, _, hl⟩ := exists_etale_appLE_root (i ≫ g) (t a)
      (fun x _ => h a (show i x ∈ (⊤ : X.Opens) from trivial)) hu hn0
    refine ⟨W, l ≫ i, inferInstance, inferInstance, inferInstance, ?_⟩
    rw [Category.assoc]
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hl
    · exact (hi b hb).precomp l

end AlgebraicGeometry.Scheme.Hom
