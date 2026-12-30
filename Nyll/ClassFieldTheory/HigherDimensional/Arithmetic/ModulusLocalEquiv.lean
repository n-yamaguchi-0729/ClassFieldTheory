/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.ModulusLocal
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Topology
import Mathlib.Topology.Algebra.IsOpenUnits

/-! # Completion of local congruence quotients

The local term of the divisor group with modulus may be computed with
rational functions. Density in the completion gives all classes because
the higher unit group is open.
-/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]
    (I : Ideal (𝓞 K))

open RayClass ClassFieldTheory

variable (v : HeightOneSpectrum (𝓞 K))

/-- The rational units are dense in the multiplicative group of the completion. -/
theorem denseRange_finiteComponent_principal :
    DenseRange ((IdeleGroup.finiteComponent v).comp (IdeleGroup.principalIdele K)) := by
  intro y
  rw [mem_closure_iff]
  intro s hs hy
  have ho : IsOpenMap (Units.val : (v.adicCompletion K)ˣ → v.adicCompletion K) :=
    IsOpenUnits.isOpenEmbedding_unitsVal.isOpenMap
  obtain ⟨x, b, hb, he⟩ := (v.denseRange_algebraMap K).exists_mem_open (ho s hs)
    ((show s.Nonempty from ⟨y, hy⟩).image _)
  have hx : x ≠ 0 := fun h => b.ne_zero (he.trans (h ▸ map_zero _))
  exact ⟨b, hb, Units.mk0 x hx, Units.ext he.symm⟩

/-- Completion preserves the local divisor term even at a prime in the modulus. -/
def localCompletedEquiv : (Kˣ ⧸ congruenceAt K I v) ≃*
    ((v.adicCompletion K)ˣ ⧸ rayLocalHigherUnitGroup v ((rayModulus K I).finitePart v)) := by
  let S := rayLocalHigherUnitGroup v ((rayModulus K I).finitePart v)
  let q := QuotientGroup.mk' S
  let f := (IdeleGroup.finiteComponent v).comp (IdeleGroup.principalIdele K)
  letI : DiscreteTopology ((v.adicCompletion K)ˣ ⧸ S) :=
    QuotientGroup.discreteTopology (isOpen_rayLocalHigherUnitGroup v _)
  have hd : DenseRange (q.comp f) :=
    (QuotientGroup.mk'_surjective S).denseRange.comp
      (denseRange_finiteComponent_principal K v) QuotientGroup.continuous_mk
  refine QuotientGroup.liftEquiv _ (φ := q.comp f) (denseRange_discrete.mp hd) ?_
  rw [← MonoidHom.comap_ker, QuotientGroup.ker_mk']
  rfl

@[simp]
theorem localCompletedEquiv_mk (x : Kˣ) :
    localCompletedEquiv K I v (QuotientGroup.mk x) =
      QuotientGroup.mk (IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K x)) := rfl

/-- The local class of a completed unit in the rational divisor term. -/
def localSymbol : (v.adicCompletion K)ˣ →* (Kˣ ⧸ congruenceAt K I v) :=
  (localCompletedEquiv K I v).symm.toMonoidHom.comp (QuotientGroup.mk' _)

@[simp]
theorem localCompletedEquiv_localSymbol (x : (v.adicCompletion K)ˣ) :
    localCompletedEquiv K I v (localSymbol K I v x) = QuotientGroup.mk x :=
  (localCompletedEquiv K I v).apply_symm_apply _

@[simp]
theorem localSymbol_principal (x : Kˣ) :
    localSymbol K I v (IdeleGroup.finiteComponent v (IdeleGroup.principalIdele K x)) =
      QuotientGroup.mk x :=
  (localCompletedEquiv K I v).symm_apply_apply (QuotientGroup.mk x)

theorem localSymbol_eq_one_iff (x : (v.adicCompletion K)ˣ) :
    localSymbol K I v x = 1 ↔
      x ∈ rayLocalHigherUnitGroup v ((rayModulus K I).finitePart v) := by
  rw [← (localCompletedEquiv K I v).injective.eq_iff, localCompletedEquiv_localSymbol,
    map_one, QuotientGroup.eq_one_iff]

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
