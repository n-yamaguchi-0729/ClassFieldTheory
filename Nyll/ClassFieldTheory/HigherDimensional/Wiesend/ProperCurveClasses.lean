/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Compatibility
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveMap
public import Nyll.ClassFieldTheory.HigherDimensional.Curves.ClassFieldTheory

/-! # Removing all boundary terms on a proper smooth curve -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (c : X ⟶ Spec (.of k))
    [IsCurve k c] [IsProper c] [SmoothOfRelativeDimension 1 c]

local notation "η" => X.genericExtensionMorphism (SeparableClosure X.functionField)

/-- With no points at infinity, every idèle class has a divisor representative
and two such representatives agree exactly modulo rational equivalence. -/
theorem proper_curve_presentation :
    Function.Surjective (curveCycles c) ∧ (curveCycles c).ker = (ChowZero.classOf c).ker := by
  obtain ⟨ψ, hc, hi, _, he⟩ := exists_curveArtin c η
  have hψ := curveArtin_cycles c η ψ he
  have h (a : ZeroCycle X) : ψ (curveCycles c a) =
      HigherDimensionalClassFieldTheory.reciprocity c η (ChowZero.classOf c a) :=
    (DFunLike.congr_fun hψ a).trans
      (HigherDimensionalClassFieldTheory.reciprocity_classOf c η a).symm
  constructor
  · intro a
    have hd := degree_of_dense_cycles c η (curveCycles c) (curveCycles_dense c)
      (curveDegree c) (continuous_curveDegree c) (curveDegree_cycles c) ψ hc hψ a
    obtain ⟨b, ⟨_, hb⟩, _⟩ := Curves.existsUnique_of_degree c η (ψ a).toMul (curveDegree c a)
      ((profiniteDegree_eq_intCast c η _ _).mp hd)
    obtain ⟨d, rfl⟩ := ChowZero.classOf_surjective c b
    exact ⟨d, hi ((h d).trans (Additive.toMul.injective hb))⟩
  · ext a
    rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, ← hi.eq_iff,
      ← (Curves.reciprocity_injective c η).eq_iff, h, map_zero, map_zero]

/-- The comparison sends the idèle class of a divisor to its Chow class. -/
def properCurveEquiv : CurveClasses c ≃+ ChowZero c :=
  (QuotientAddGroup.quotientKerEquivOfSurjective _ (proper_curve_presentation c).1).symm.trans
    ((QuotientAddGroup.quotientAddEquivOfEq (proper_curve_presentation c).2).trans
      (QuotientAddGroup.quotientKerEquivOfSurjective _ (ChowZero.classOf_surjective c)))

@[simp]
theorem properCurveEquiv_cycles (d : ZeroCycle X) :
    properCurveEquiv c (curveCycles c d) = ChowZero.classOf c d := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective _ (proper_curve_presentation c).1
  change properCurveEquiv c (e (QuotientAddGroup.mk d)) = _
  rw [properCurveEquiv, AddEquiv.trans_apply, show
    (QuotientAddGroup.quotientKerEquivOfSurjective _ (proper_curve_presentation c).1).symm
      (e (QuotientAddGroup.mk d)) = QuotientAddGroup.mk d from e.symm_apply_apply _]
  rfl

theorem finite_curveDegree_ker : Finite (curveDegree c).ker := by
  have := Curves.finite_degreeZero c
  have he (x : CurveClasses c) : ChowZero.degree c (properCurveEquiv c x) = curveDegree c x := by
    obtain ⟨d, rfl⟩ := (proper_curve_presentation c).1 x
    rw [properCurveEquiv_cycles, ChowZero.degree_classOf]
    exact (DFunLike.congr_fun (curveDegree_cycles c) d).symm
  let f : (curveDegree c).ker → (ChowZero.degree c).ker := fun x ↦
    ⟨properCurveEquiv c x.val, (he x.val).trans x.property⟩
  exact Finite.of_injective f
    fun _ _ h ↦ Subtype.ext ((properCurveEquiv c).injective (congrArg Subtype.val h))

/-- The quotient topology is discrete on a proper smooth curve. -/
theorem discrete_curveClasses : DiscreteTopology (CurveClasses c) := by
  have := totallyDisconnected_curveClasses c
  have := finite_curveDegree_ker c
  have ho : IsOpen ((curveDegree c).ker : Set (CurveClasses c)) :=
    (isOpen_discrete ({0} : Set ℤ)).preimage (continuous_curveDegree c)
  have hf : Set.Finite ((curveDegree c).ker : Set (CurveClasses c)) := Set.toFinite _
  apply discreteTopology_of_isOpen_singleton_zero
  have he : ({0} : Set (CurveClasses c)) =
      ((curveDegree c).ker : Set (CurveClasses c)) \ (((curveDegree c).ker : Set _) \ {0}) := by
    rw [Set.sdiff_sdiff_cancel_left (Set.singleton_subset_iff.mpr (zero_mem _))]
  rw [he]
  exact ho.sdiff hf.sdiff.isClosed

end HigherDimensionalClassFieldTheory.Wiesend
