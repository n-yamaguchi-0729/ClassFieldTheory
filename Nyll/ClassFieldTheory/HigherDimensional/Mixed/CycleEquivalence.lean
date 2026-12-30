/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CycleSeparation
import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # Two-way comparison of a cofinal tower of cycle quotients with Galois theory -/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open ProCGroups.Abelian

attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete

open AlgebraicGeometry.FiniteEtale ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable {J : Type v} [Preorder J] (S : InverseSystem.{v, w} (I := J))
    [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S]

namespace CycleFamily

variable {p S} (q : CycleFamily p S) [∀ i, DiscreteTopology (S.X i)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] [IsIntegral X]
    {z : Spec (.of Ω) ⟶ X} (h : ArithmeticSequence p z)

local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "B" => Additive Π
local notation "ρ" => reciprocity p z

variable [Nonempty J] [IsDirectedOrder J] (hs : ∀ i, Function.Surjective (q.map i))

/-- The comparison isomorphism, characterized by its values on zero cycles. -/
def reciprocityEquiv (h : ArithmeticSequence p z)
    (hs : ∀ i, Function.Surjective (q.map i)) (hc : q.Cofinal) :
    S.inverseLimit ≃ₜ+ B := by
  have : CompactSpace B := inferInstanceAs (CompactSpace Π)
  exact (S.addEquivOfSeparating _ (q.compatible_ofCycles h)
    (fun i => h.surjective_ofCycles (q.map i) (q.respects i) (hs i))
    (q.separates_of_cofinal h hc)).symm

variable (hc : q.Cofinal)

theorem reciprocityEquiv_symm (x : B) :
    (q.reciprocityEquiv h hs hc).symm x = q.fromGalois h x := rfl

@[simp]
theorem projection_reciprocityEquiv_symm_artin (i : J) (a : ZeroCycle X) :
    S.projection i ((q.reciprocityEquiv h hs hc).symm (artin p z a)) = q.map i a :=
  q.projection_fromGalois_artin h i a

/-- The same formula in the other direction, without any chosen representatives. -/
theorem reciprocityEquiv_apply (x : S.inverseLimit) (a : ZeroCycle X)
    (hx : ∀ i, S.projection i x = q.map i a) :
    q.reciprocityEquiv h hs hc x = artin p z a := by
  apply (q.reciprocityEquiv h hs hc).symm.injective
  rw [ContinuousAddEquiv.symm_apply_apply]
  exact S.ext fun i => (hx i).trans (q.projection_reciprocityEquiv_symm_artin h hs hc i a).symm

omit [Nonempty J] [IsDirectedOrder J] in
/-- Any continuous reciprocity map taking the prescribed cycle values
is already a left inverse. -/
theorem leftInverse_of_artin (r : S.inverseLimit → B) (hr : Continuous r)
    (he : ∀ a, r (q.fromGalois h (artin p z a)) = artin p z a) :
    Function.LeftInverse r (q.fromGalois h) := by
  have : T2Space B := inferInstanceAs (T2Space Π)
  have e : r ∘ q.fromGalois h = id :=
    h.dense_artin.equalizer (hr.comp (q.fromGalois h).continuous) continuous_id (funext he)
  exact congrFun e

include hs in
/-- No injectivity or surjectivity of the comparison is assumed. -/
theorem bijective_of_artin (r : S.inverseLimit → B) (hr : Continuous r)
    (he : ∀ a, r (q.fromGalois h (artin p z a)) = artin p z a) :
    Function.Bijective r := by
  have hl := q.leftInverse_of_artin h r hr he
  have hs' := q.surjective_fromGalois h hs
  exact ⟨fun x y heq => by
    obtain ⟨a, rfl⟩ := hs' x
    obtain ⟨b, rfl⟩ := hs' y
    rw [hl a, hl b] at heq
    rw [heq], hl.surjective⟩

end CycleFamily

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
