/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.RationalSections
public import Nyll.SchemeTheory.Nisnevich.GenericLift
public import Nyll.SchemeTheory.Nisnevich.LocalSections
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # A scalar representative on a dense open -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich

namespace HigherDimensionalClassFieldTheory.KatoSaito

attribute [local instance] Scheme.smallNisnevichGrothendieck

variable {X : Scheme.{u}} {I J L : X.IdealSheafData}

open Stacks.EtaleCohomology (smallEtaleBaseChange)

variable {K : Type u} [Field K] (p : Spec (.of K) ⟶ X)

/-- Rational sections over a test object whose generic fibre is the
generic point are exactly scalars. -/
theorem rationalSection_surjective (V : X.Etale) [IsIso (pullback.snd V.hom p)] :
    Function.Surjective (rationalSection p V) := by
  let e := (Scheme.ΓSpecIso (CommRingCat.of K)).symm ≪≫
    Scheme.Γ.mapIso (asIso (pullback.snd V.hom p)).op
  let u := (Units.mapEquiv e.commRingCatIsoToRingEquiv.toMulEquiv).toAdditive.trans
    (unitSections ((smallEtaleBaseChange p).obj V)).symm
  exact u.surjective

variable [IsIntegral X] [IsDominant p]

theorem isIso_generic_pullback (U : X.Opens) (hU : genericPoint X ∈ U) :
    IsIso (pullback.snd U.ι p) := by
  obtain ⟨t, ht⟩ := p.denseRange.exists_mem_open U.isOpen ⟨genericPoint X, hU⟩
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  apply TopologicalSpace.Opens.ext
  change Set.range (pullback.snd U.ι p) = Set.univ
  rw [Scheme.Pullback.range_snd, Scheme.Opens.range_ι]
  exact Set.eq_univ_of_forall fun y => (Subsingleton.elim t y) ▸ ht

/-- A divisor is represented by a single generic scalar on a Zariski
neighbourhood of the generic point. This will force finite support on
an arithmetic curve. -/
theorem exists_scalar_on_dense_open (I : X.IdealSheafData) (D : globalDivisors p I) :
    ∃ (U : X.Opens) (_ : genericPoint X ∈ U) (a : Additive Kˣ),
      ∀ x ∈ U, AgreeAtPoint (divisorSheaf p I) x D (scalarDivisor p I (baseObject X) a) := by
  obtain ⟨U, hU, r, t, ht⟩ := exists_lift_on_dense_open (principal p I) D
  have : IsIso (pullback.snd (Scheme.Etale.mk U.ι).hom p) := isIso_generic_pullback p U hU
  obtain ⟨a, rfl⟩ := rationalSection_surjective p (Scheme.Etale.mk U.ι) t
  have hr : r.left = U.ι := (Category.comp_id _).symm.trans (MorphismProperty.Over.w r)
  have : IsOpenImmersion r.left := hr.symm ▸ inferInstanceAs (IsOpenImmersion U.ι)
  refine ⟨U, hU, a, fun x hx => agreeAtPoint_of_map_eq r ?_ ?_⟩
  · rw [hr, Scheme.Opens.range_ι]
    exact hx
  · rw [scalarDivisor_map]
    exact ht.symm

end HigherDimensionalClassFieldTheory.KatoSaito
