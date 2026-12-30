/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.HenselianIdeles
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.RayClass.ReducedBoundary
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.Completion.Approximation

/-! # Approximation of idèles by henselian components at a prescribed modulus -/

public section

open AlgebraicCurve

namespace FunctionField.RayClass

variable {k K : Type*} [Field k] [Field K] [Algebra k K]

/-- The original multiplicative group is dense in each local factor. -/
theorem denseRange_placeCompletionUnits (w : Place k K) :
    DenseRange (Units.map (algebraMap K w.adicCompletion).toMonoidHom) := by
  let v : Unit → Place k K := fun _ => w
  have hd := denseRange_pi_placeCompletionUnits v (fun _ _ _ => Subsingleton.elim _ _)
  have hs : Function.Surjective (fun a : (∀ i, (v i).adicCompletionˣ) => a ()) :=
    fun a => ⟨fun _ => a, rfl⟩
  exact hs.denseRange.comp hd (continuous_apply (A := fun i => (v i).adicCompletionˣ) ())

variable [Finite k] [Algebra (RatFunc k) K] [IsScalarTower k (RatFunc k) K]
    [FunctionField k K] {I : Type*} (v : I → Place k K)

/-- One may choose the approximating component in the global field at
every place independently. No restriction on the index set is needed. -/
theorem exists_henselianIdele_mod (m : Modulus k K) (a : IdeleGroup k K) :
    ∃ b : IdeleGroup k K, b ∈ henselianIdeles v ∧ b / a ∈ congruenceSubgroup m := by
  have he (w : Place k K) : ∃ t : Kˣ,
      Units.map (algebraMap K w.adicCompletion).toMonoidHom t / a w ∈
        localHigherUnitGroup w (m w) := by
    refine (denseRange_placeCompletionUnits w).exists_mem_open
      ((isOpen_localHigherUnitGroup w (m w)).preimage
        (continuous_id.div' (continuous_const (y := a w)))) ?_
    refine ⟨a w, ?_⟩
    change a w / a w ∈ localHigherUnitGroup w (m w)
    rw [div_self']
    exact Subgroup.one_mem _
  choose t ht using he
  let b (w : Place k K) := Units.map (algebraMap K w.adicCompletion).toMonoidHom (t w)
  have hb : ∀ᶠ w in Filter.cofinite, b w ∈ w.adicCompletionIntegers.units := by
    refine (IdeleGroup.eventually_mem_localUnits a).mono fun w hw => ?_
    have hu := localHigherUnitGroup_le_localUnits w (m w) (ht w)
    exact (div_mul_cancel (b w) (a w)) ▸ (w.adicCompletionIntegers.units.mul_mem hu hw)
  refine ⟨⟨b, hb⟩, ?_, fun w => ht w⟩
  exact fun w _ => (separableClosure K w.adicCompletion).algebraMap_mem (t w : K)

end FunctionField.RayClass
