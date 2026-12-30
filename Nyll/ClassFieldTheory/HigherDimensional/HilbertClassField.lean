/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Classification
public import Nyll.ClassFieldTheory.HigherDimensional.Splitting
public import Nyll.SchemeTheory.Cycles.Zero.DegreeQuotient
import Nyll.SchemeTheory.Normalization.FiniteSeparable

/-! # The unramified class field normalized by a degree-one zero-cycle -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [IsProper p] [Smooth p] (hp : IsProjectiveMorphism p)
    {b : ChowZero p} (hb : ChowZero.degree p b = 1)

include hp hb in
/-- A degree-one class defines an abelian class field with deck group the
degree-zero Chow group. It dominates every abelian cover in which this class
is a norm. A rational point of the variety is not needed. -/
theorem exists_hilbert_class_field :
    ∃ (W : FiniteEtale X) (_ : IsGalois W) (_ : IsMulCommutative (Aut W)),
      normSubgroup p W = AddSubgroup.zmultiples b ∧
      Nonempty (Aut W ≃* Multiplicative (ChowZero.degree p).ker) ∧
      ∀ (V : FiniteEtale X) [IsGalois V] [IsMulCommutative (Aut V)],
        Nonempty (W ⟶ V) ↔ b ∈ normSubgroup p V := by
  let z := X.genericExtensionMorphism (AlgebraicClosure X.functionField)
  have := (isClassFieldTheory_integral p hp z).finite
  let e := ChowZero.degreeQuotientEquiv hb
  have : Finite (ChowZero p ⧸ AddSubgroup.zmultiples b) := Finite.of_equiv _ e.symm.toEquiv
  obtain ⟨W, hg, ha, hw, ⟨i⟩⟩ := exists_abelianCover_of_finite_index p hp
    (AddSubgroup.zmultiples b)
  refine ⟨W, hg, ha, hw, ⟨i.trans (AddEquiv.toMultiplicative e)⟩, ?_⟩
  intro V _ _
  rw [nonempty_hom_iff_norm_le p hp W V, hw, AddSubgroup.zmultiples_le]

include hp hb in
/-- A point splits in the normalized class field exactly when its class
equals the specified multiple of the splitting class. -/
theorem hilbert_class_field_splitting (W : FiniteEtale X) [IsGalois W]
    [IsMulCommutative (Aut W)] (hw : normSubgroup p W = AddSubgroup.zmultiples b)
    (x : closedPoints X) :
    let a := ChowZero.classOf p (ZeroCycle.point x)
    (∃ j : Spec (X.residueField x.val) ⟶ W.left, j ≫ W.hom = X.fromSpecResidueField x.val) ↔
      a = ChowZero.degree p a • b := by
  intro a
  rw [← point_mem_normSubgroup_iff p hp W x, hw, ChowZero.mem_zmultiples_iff_degree hb]

include hp in
/-- One finite abelian cover detects equality of classes in every degree
fibre simultaneously, even when the variety has no rational point. -/
theorem exists_cover_testing_rational_equivalence [GeometricallyIntegral p] :
    ∃ (W : FiniteEtale X) (_ : IsGalois W) (_ : IsMulCommutative (Aut W)),
      ∀ a c : ChowZero p, ChowZero.degree p a = ChowZero.degree p c →
        (a - c ∈ normSubgroup p W ↔ a = c) := by
  let z := X.genericExtensionMorphism (AlgebraicClosure X.functionField)
  have := geometricallyConnected_of_geometricallyIrreducible p
  obtain ⟨b, h⟩ := (isClassFieldTheory p hp z).surjective_degree 1
  obtain ⟨W, hg, ha, hw, -⟩ := exists_hilbert_class_field p hp h
  refine ⟨W, hg, ha, fun a c he ↦ ?_⟩
  rw [hw, ChowZero.sub_mem_zmultiples_iff h he]

end HigherDimensionalClassFieldTheory
