/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.SplitBoundary
public import Nyll.SchemeTheory.Divisors.LocalComplement
public import Nyll.AlgebraicCurves.Geometry.Schemes.Morphisms.HomInvertibleKerCompEqId

/-! # The effective Cartier divisor of a split boundary -/

public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X S A : Scheme.{u}} {f : X ⟶ S} [IsSeparated f]
    [SmoothOfRelativeDimension 1 f] {j : A ⟶ X} [IsOpenImmersion j]

/-- A smooth curve family with split boundary is the complement of
the effective Cartier divisor cut out by the product of the section
ideals. This also includes the empty divisor. -/
theorem HasSplitBoundary.exists_cartier (h : HasSplitBoundary f j) :
    ∃ (D : X.EffectiveCartierDivisor) (e : A ≅ D.val.supportComplement.toScheme),
      e.hom ≫ D.val.supportComplement.ι = j := by
  classical
  obtain ⟨n, s, hs⟩ := h
  let I (a : Fin n) := (s.point a).ker
  have hi (F : Finset (Fin n)) : (∏ a ∈ F, I a).IsInvertible := by
    induction F using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, Scheme.IdealSheafData.one_eq_top]
      exact Scheme.IdealSheafData.isInvertible_top
    | insert a F ha ih =>
      rw [Finset.prod_insert ha]
      exact (Scheme.Hom.isInvertible_ker_of_comp_eq_id (s.point a) (s.over a)).mul ih
  let D : X.EffectiveCartierDivisor := ⟨_, (hi Finset.univ).isEffectiveCartier⟩
  have he (a : Fin n) : ((I a).support : Set X) = Set.range (s.point a) := by
    have : IsClosedImmersion (s.point a ≫ f) := by rw [s.over]; infer_instance
    have : IsClosedImmersion (s.point a) := IsClosedImmersion.of_comp _ f
    rw [show I a = (s.point a).ker from rfl, Scheme.Hom.support_ker,
      (s.point a).isClosedEmbedding.isClosed_range.closure_eq]
  have hd : (D.val.support : Set X) = (Set.range j)ᶜ := by
    change ((∏ a, I a).support : Set X) = _
    rw [Scheme.IdealSheafData.support_finset_prod, Closeds.coe_finset_sup, Finset.sup_eq_iSup]
    ext x
    simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, Function.comp_apply, he,
      Finset.mem_univ, exists_true_left, Set.mem_compl_iff]
    exact ⟨fun ⟨a, y, hy⟩ => hy ▸ s.mem a y, hs x⟩
  have hr : Set.range j = Set.range D.val.supportComplement.ι := by
    rw [Scheme.Opens.range_ι]
    change Set.range j = (D.val.support : Set X)ᶜ
    rw [hd, compl_compl]
  exact ⟨D, IsOpenImmersion.isoOfRangeEq _ _ hr, IsOpenImmersion.isoOfRangeEq_hom_fac _ _ hr⟩

end AlgebraicGeometry
