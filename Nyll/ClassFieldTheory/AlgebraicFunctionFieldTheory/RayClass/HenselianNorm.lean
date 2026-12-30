/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianIdeles
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianCompletion
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Idele.Extension.IntrinsicNorm

/-! # Field norms preserve henselian idèles -/

public section

open AlgebraicCurve
open scoped AlgebraicCurve.Place

namespace FunctionField.RayClass

variable {k K L : Type*} [Field k] [Finite k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [Algebra K L] [IsScalarTower k K L]
    [FiniteDimensional K L] [Algebra.EssFiniteType k K]
    (hd : Algebra.trdeg k K = 1)

include hd in
/-- The local field norm along a finite extension preserves the
henselian subfield, even if the extension is inseparable. -/
theorem localNormOver_mem_henselian (v : Place k K) (w : Place k L) (hw : w.restrict K = v)
    (a : w.adicCompletionˣ) (ha : (a : w.adicCompletion) ∈ separableClosure L w.adicCompletion) :
    (IdeleGroup.localNormOver v w hw a : v.adicCompletion) ∈
      separableClosure K v.adicCompletion := by
  subst v
  have : IsScalarTower K (w.restrict K).adicCompletion w.adicCompletion :=
    IsScalarTower.of_algebraMap_eq fun x => by
      rw [IsScalarTower.algebraMap_apply K L w.adicCompletion]
      exact Place.adicCompletionComap_algebraMap_algebraMap K w x
  obtain ⟨aRK, ht, hf⟩ :=
    ClassFieldTheory.FunctionField.exists_ratFuncAlgebra_of_trdeg_eq_one hd
  have hi : IsIntegral K (a : w.adicCompletion) :=
    isIntegral_trans _ (mem_separableClosure_iff.mp ha).isIntegral
  exact mem_separableClosure_iff.mpr (isSeparable_of_completion_isAlgebraic (w.restrict K)
    (Algebra.isIntegral_norm (w.restrict K).adicCompletion hi).isAlgebraic)

include hd in
/-- If interior places map to interior places, every omitted place
downstairs receives only henselian factors in the norm. -/
theorem norm_mem_henselianIdeles {I J : Type*} (v : I → Place k K) (w : J → Place k L)
    (h : ∀ j, (w j).restrict K ∈ Set.range v) {a : IdeleGroup k L} (ha : a ∈ henselianIdeles w) :
    IdeleGroup.norm (K := K) a ∈ henselianIdeles v := by
  intro u hu
  rw [← IdeleGroup.component_apply, IdeleGroup.component_norm, Units.coe_prod]
  refine (separableClosure K u.adicCompletion).prod_mem fun s _ => ?_
  have he := (Place.mem_fiberOver u).mp s.property
  apply localNormOver_mem_henselian hd _ _ he _ (ha _ ?_)
  rintro ⟨j, hj⟩
  have hi : (w j).restrict K = u := by rw [hj, he]
  exact hu (hi ▸ h j)

end FunctionField.RayClass
