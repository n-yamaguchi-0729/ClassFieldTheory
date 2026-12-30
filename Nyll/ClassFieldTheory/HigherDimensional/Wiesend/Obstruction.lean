/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.ProfiniteDegree
public import Nyll.ClassFieldTheory.HigherDimensional.ZeroCycles.Degree
public import Nyll.GaloisCohomology.ProfiniteIntegers.GeometricSequence

/-! # The last map in the geometric class field theory sequence -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace ProCGroups.Abelian
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale ClassFormation

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k)) (z : Spec (.of Ω) ⟶ X)

local notation "G" => Additive (TopologicalAbelianization π₁ᵉᵗ(z))

/-- Profinite degree modulo integral degrees, normalized over the given
field. The arithmetic Frobenius of this field has degree one. -/
def degreeObstruction :
    G →+ ZHat ⧸ (Int.castRingHom ZHat).toAddMonoidHom.range :=
  degreeModInt.comp (MonoidHom.toAdditiveLeft (profiniteDegree p z).toMonoidHom)

variable [LocallyOfFiniteType p] [IsIntegral X]

omit [Finite k] in
/-- Positive integral degrees exist even over a nontrivial field of constants. -/
theorem exists_positive_cycle : ∃ a : ZeroCycle X, 0 < ZeroCycle.degree p a := by
  have := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X))
    isClosed_univ.isLocallyClosed
  refine ⟨ZeroCycle.point ⟨x, hx⟩, ?_⟩
  rw [ZeroCycle.degree_point]
  exact Int.natCast_pos.mpr (p.residueDegree_pos_of_closed _)

/-- A single closed point supplies every degree class modulo the integers.
No properness or Chebotarev hypothesis is required. -/
theorem degreeObstruction_surjective : Function.Surjective (degreeObstruction p z) := by
  obtain ⟨t, ht⟩ := exists_positive_cycle p
  have hd (a : Multiplicative (ZeroCycle X)) :
      (profiniteDegree p z ((artin p z).toMultiplicativeLeft a)).toAdd =
        (ZeroCycle.degree p a.toAdd : ZHat) := by
    let := Fintype.ofFinite k
    exact (profiniteDegree_eq_intCast p z _ _).mpr (artin_degree p z (AlgebraicClosure k) a.toAdd)
  have h := degreeDefect_surjective (ZeroCycle.degree p).toMultiplicative
    (artin p z).toMultiplicativeLeft (profiniteDegree p z) hd (t := Multiplicative.ofAdd t) ht
  intro x
  obtain ⟨g, hg⟩ := h (Multiplicative.ofAdd x)
  exact ⟨Additive.ofMul g, congrArg Multiplicative.toAdd hg⟩

end HigherDimensionalClassFieldTheory
