/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.Algebra.MvPolynomial.Equiv
public import StacksFrontier.AlgebraicGeometry.Scheme.SectionsAlgebraOverBase

/-! # An affine chart fibred in smooth curves -/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}}

/-- The polynomial projection dropping one coordinate. -/
private theorem polynomial_projection (k : Type u) [CommRing k] (n : ℕ) :
    ∃ q : Spec (.of (MvPolynomial (Fin (n + 1)) k)) ⟶ Spec (.of (MvPolynomial (Fin n) k)),
      SmoothOfRelativeDimension 1 q ∧
        q ≫ Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k))) =
          Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin (n + 1)) k))) := by
  let R := MvPolynomial (Fin n) k
  let S := MvPolynomial (Fin (n + 1)) k
  let e := (MvPolynomial.finSuccEquiv k n).symm
  let : Algebra R S := (e.toRingHom.comp Polynomial.C).toAlgebra
  let f : Polynomial R ≃ₐ[R] S := AlgEquiv.ofCommutes e.toRingEquiv (fun _ ↦ rfl)
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 R (Polynomial R) :=
    .of_algEquiv 1 (MvPolynomial.uniqueAlgEquiv R (Fin 1))
  have : Algebra.IsStandardSmoothOfRelativeDimension 1 R S := .of_algEquiv 1 f
  refine ⟨Spec.map (CommRingCat.ofHom (algebraMap R S)), ?_, ?_⟩
  · rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension 1)]
    refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
    exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap 1).mpr inferInstance
  · rw [← Spec.map_comp]
    congr 1
    ext c : 2
    change e (Polynomial.C (algebraMap k R c)) = _
    rw [← Polynomial.algebraMap_apply, AlgEquiv.commutes]
    rfl

/-- The standard affine neighbourhood has an étale map to affine space
over the given ground field. -/
theorem exists_smooth_affine_chart [IsIntegral X] (p : X ⟶ Spec (.of k))
    (n : ℕ) [SmoothOfRelativeDimension n p] (x : X) :
    ∃ (Y : Scheme.{u}) (j : Y ⟶ X)
      (i : Y ⟶ Spec (.of (MvPolynomial (Fin n) k))),
      IsAffine Y ∧ IsIntegral Y ∧ IsOpenImmersion j ∧ Etale i ∧
      i ≫ Spec.map (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin n) k))) = j ≫ p ∧
      x ∈ Set.range j := by
  obtain ⟨U, _, V, hV, hx, e, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := p) x
  have hU : U = ⊤ := by
    apply top_unique
    intro y _
    rw [Subsingleton.elim y (p x)]
    exact e hx
  subst U
  let R : Type u := Γ(X, V)
  let : Algebra k R := (p.sectionsRingMap V).hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension n k R :=
    (RingHom.isStandardSmoothOfRelativeDimension_respectsIso (n := n)).2 _
      (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv hs
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial
    (R := k) (S := R) (n := n)
  let i := Spec.map (CommRingCat.ofHom g.toRingHom)
  have : Etale i := (HasRingHomProperty.Spec_iff (P := @Etale)).2 hg
  have : Nonempty (Spec (.of R)) := by
    have hm : x ∈ Set.range hV.fromSpec := hV.range_fromSpec.symm ▸ hx
    exact hm.nonempty
  refine ⟨Spec (.of R), hV.fromSpec, i, inferInstance,
    isIntegral_of_isOpenImmersion hV.fromSpec, inferInstance, inferInstance, ?_,
    hV.range_fromSpec.symm ▸ hx⟩
  · have hp : hV.fromSpec ≫ p = Spec.map (p.sectionsRingMap V) := by
      unfold Scheme.Hom.sectionsRingMap
      rw [Spec.map_comp, ← Scheme.isoSpec_Spec_inv, ← IsAffineOpen.fromSpec_top]
      exact (IsAffineOpen.SpecMap_appLE_fromSpec p (isAffineOpen_top _) hV
        (by simp only [TopologicalSpace.Opens.map_top, le_top])).symm
    rw [hp]
    unfold i
    rw [← Spec.map_comp]
    congr 1
    ext a
    exact g.commutes a

/-- A smooth family of relative dimension `n + 1` over an integral scheme
has an affine neighbourhood of each point admitting a smooth map of relative
dimension one to a smooth integral affine family of relative dimension `n`.
All the morphisms are over the original base. -/
theorem exists_smooth_curve_chart {S : Scheme.{u}} [IsIntegral S] [IsIntegral X]
    (p : X ⟶ S) (n : ℕ) [SmoothOfRelativeDimension (n + 1) p] (x : X) :
    ∃ (Y W : Scheme.{u}) (j : Y ⟶ X) (r : Y ⟶ W) (t : W ⟶ S),
      IsAffine Y ∧ IsIntegral Y ∧ IsAffine W ∧ IsIntegral W ∧ IsOpenImmersion j ∧
      SmoothOfRelativeDimension 1 r ∧ SmoothOfRelativeDimension n t ∧ r ≫ t = j ≫ p ∧
      x ∈ Set.range j := by
  obtain ⟨U, hU, V, hV, hx, e, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n + 1) (f := p) x
  let A := Γ(S, U)
  let B := Γ(X, V)
  have : Nonempty U := ⟨⟨p x, e hx⟩⟩
  have : IsDomain A := IsIntegral.component_integral U
  let : Algebra A B := (p.appLE U V e).hom.toAlgebra
  have : Algebra.IsStandardSmoothOfRelativeDimension (n + 1) A B :=
    (RingHom.isStandardSmoothOfRelativeDimension_algebraMap (n + 1)).mp hs
  obtain ⟨g, hg⟩ := Algebra.IsStandardSmoothOfRelativeDimension.exists_etale_mvPolynomial
    (R := A) (S := B) (n := n + 1)
  let i := Spec.map (CommRingCat.ofHom g.toRingHom)
  have : Etale i := (HasRingHomProperty.Spec_iff (P := @Etale)).2 hg
  let t := Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin n) A)))
  have : SmoothOfRelativeDimension n t := by
    unfold t
    rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
    refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
    exact (RingHom.isStandardSmoothOfRelativeDimension_algebraMap n).mpr inferInstance
  have hm : x ∈ Set.range hV.fromSpec := hV.range_fromSpec.symm ▸ hx
  have : Nonempty (Spec (.of B)) := hm.nonempty
  obtain ⟨q, hq, he⟩ := polynomial_projection A n
  refine ⟨_, _, hV.fromSpec, i ≫ q, t ≫ hU.fromSpec, inferInstance,
    isIntegral_of_isOpenImmersion hV.fromSpec, inferInstance, inferInstance,
    inferInstance, smoothOfRelativeDimension_comp 0 1 i q,
    smoothOfRelativeDimension_comp n 0 t _, ?_, hm⟩
  have hi : (i ≫ q) ≫ t = Spec.map (p.appLE U V e) := by
    unfold t i
    rw [Category.assoc, he, ← Spec.map_comp]
    congr 1
    ext a
    exact g.commutes a
  rw [← Category.assoc, hi, IsAffineOpen.SpecMap_appLE_fromSpec p hU hV e]

end AlgebraicGeometry
