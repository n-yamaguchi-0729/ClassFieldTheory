/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.PolynomialLine
public import Nyll.SchemeTheory.ProjectiveSpace.AffineLine

/-! # R-equivalence in the image of an affine space -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.ProjSpace

variable {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {Y : Scheme.{u}} [IsIntegral Y] (q : Y ⟶ Spec (.of k)) [IsProper q]

/-- Recover the algebra homomorphism of a rational point in a chart. -/
theorem exists_evaluation (x : Spec (.of k) ⟶ Spec (.of A))
    (hx : x ≫ Spec.map (CommRingCat.ofHom (algebraMap k A)) = 𝟙 _) :
    ∃ a : A →ₐ[k] k, x = Spec.map (CommRingCat.ofHom a.toRingHom) := by
  let r := Spec.preimage x
  have h : CommRingCat.ofHom (algebraMap k A) ≫ r = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, show Spec.map r = x from Spec.map_preimage x, hx]
  let a : A →ₐ[k] k :=
    { r.hom with
      commutes' := fun t ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) t }
  exact ⟨a, (Spec.map_preimage x).symm⟩

/-- Any two rational points in the image of an affine space belong to
the same R-equivalence class on a proper variety. -/
theorem rEquivalent_of_affineSpace {ι : Type*} (e : MvPolynomial ι k ≃ₐ[k] A)
    (j : Spec (.of A) ⟶ Y)
    (hj : j ≫ q = Spec.map (CommRingCat.ofHom (algebraMap k A)))
    (x y : Spec (.of k) ⟶ Spec (.of A)) (hx : (x ≫ j) ≫ q = 𝟙 _)
    (hy : (y ≫ j) ≫ q = 𝟙 _) :
    REquivalent q (x ≫ j) (y ≫ j) := by
  rw [Category.assoc, hj] at hx hy
  obtain ⟨a, rfl⟩ := exists_evaluation x hx
  obtain ⟨b, rfl⟩ := exists_evaluation y hy
  obtain ⟨c, ha, hb⟩ := exists_line_of_polynomialEquiv e a b
  let m := Spec.map (CommRingCat.ofHom c.toRingHom) ≫ j
  have hm : m ≫ q = Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k))) := by
    have h : c.toRingHom.comp (algebraMap k A) = algebraMap k (Polynomial k) :=
      RingHom.ext c.commutes
    unfold m
    rw [Category.assoc,
      hj, ← Spec.map_comp, ← CommRingCat.ofHom_comp, h]
  have he (t : k) :
      Spec.map (CommRingCat.ofHom (Polynomial.aeval t).toRingHom) ≫ m =
        Spec.map (CommRingCat.ofHom ((Polynomial.aeval t).comp c).toRingHom) ≫ j := by
    unfold m
    rw [← Category.assoc, ← Spec.map_comp]
    rfl
  have hr := rEquivalent_of_affineLine q m hm 0 1
  rwa [he, he, ha, hb] at hr

end AlgebraicGeometry.ProjSpace
