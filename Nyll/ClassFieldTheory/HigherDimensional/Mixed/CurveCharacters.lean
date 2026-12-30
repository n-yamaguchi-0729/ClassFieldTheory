/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveContinuity
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ArithmeticSequence
public import Nyll.ProCGroups.Abelian.CorrespondenceExtension

/-! # Extending a homomorphism on zero cycles by its Frobenius values -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (z : Spec (.of Ω) ⟶ X)

local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "B" => Additive Π
local notation "ρ" => reciprocity p z

attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete

namespace ArithmeticSequence

variable {p z} (h : ArithmeticSequence p z)

include h in
theorem dense_artin : DenseRange (artin p z) := by
  have he : (artin p z : ZeroCycle X → B) = ρ ∘ cycles p :=
    funext fun a => (reciprocity_cycles p z a).symm
  rw [he]
  exact h.surjective.denseRange.comp (cycles_dense p) (continuous_reciprocity p z)

variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A]
    (f : ZeroCycle X →+ A)

include h in
/-- The sole extension condition is a possibly different open condition on
each curve. This applies to arbitrary discrete abelian targets. -/
theorem respectsCurveRelations_iff_artin :
    RespectsCurveRelations p f ↔ ∃! g : B →ₜ+ A, ∀ a, g (artin p z a) = f a := by
  constructor
  · intro hf
    obtain ⟨g, he, -⟩ := (respectsCurveRelations_iff_wiesend p f).mp hf
    let U : OpenAddSubgroup (Classes p) :=
      ⟨g.toAddMonoidHom.ker, (isOpen_discrete {0}).preimage g.continuous⟩
    have := QuotientAddGroup.discreteTopology U.isOpen
    obtain ⟨t, ⟨ht, ht'⟩, -⟩ :=
      (h.corresponds U).existsUnique_extension g.toAddMonoidHom h.surjective.denseRange
    have et (a) : t (artin p z a) = f a := by
      rw [← reciprocity_cycles]
      exact (DFunLike.congr_fun ht' (cycles p a)).trans (he a)
    refine ⟨⟨t, ht⟩, et, fun k hk => ?_⟩
    exact DFunLike.coe_injective (h.dense_artin.equalizer k.continuous ht
      (funext fun a => (hk a).trans (et a).symm))
  · rintro ⟨g, he, -⟩
    let r : Classes p →ₜ+ B := ⟨ρ, continuous_reciprocity p z⟩
    refine respectsCurveRelations_of_lift p f (g.comp r) fun a => ?_
    exact (congrArg g (reciprocity_cycles p z a)).trans (he a)

/-- The continuous map on the abelian fundamental group with specified
values on Frobenius cycles. -/
def ofCycles (h : ArithmeticSequence p z) (hf : RespectsCurveRelations p f) : B →ₜ+ A :=
  ((h.respectsCurveRelations_iff_artin f).mp hf).choose

variable (hf : RespectsCurveRelations p f)

@[simp]
theorem ofCycles_artin (a : ZeroCycle X) : h.ofCycles f hf (artin p z a) = f a :=
  ((h.respectsCurveRelations_iff_artin f).mp hf).choose_spec.1 a

theorem surjective_ofCycles (hs : Function.Surjective f) :
    Function.Surjective (h.ofCycles f hf) := by
  intro t
  obtain ⟨a, rfl⟩ := hs t
  exact ⟨_, h.ofCycles_artin f hf a⟩

include h hf in
theorem finite_ofCycles (hs : Function.Surjective f) : Finite A := by
  have : CompactSpace B := inferInstanceAs (CompactSpace Π)
  have hr : IsCompact (Set.range (h.ofCycles f hf)) :=
    isCompact_range (h.ofCycles f hf).continuous
  rw [Set.range_eq_univ.mpr (h.surjective_ofCycles f hf hs)] at hr
  exact Set.finite_univ_iff.mp hr.finite_of_discrete

end ArithmeticSequence

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
