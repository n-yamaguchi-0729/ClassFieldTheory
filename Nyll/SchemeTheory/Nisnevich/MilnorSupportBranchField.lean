/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportBranchDepth
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportAffine
import StacksFrontier.AlgebraicGeometry.SemilocalFibre.Basic
import Mathlib.RingTheory.LocalProperties.Semilocal

/-! # Conductor control across a birational field identification -/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open Function IsLocalRing

namespace Modification

open DVR Stacks.RingTheory.SemilocalModuleFinite

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsDomain R]
    (S : Type u) [CommRing S] [Algebra R S] [Module.Finite R S]
    (A : MaximalSpectrum S → Type u) [∀ p, CommRing (A p)] [∀ p, Algebra S (A p)]
    [∀ p, IsLocalization.AtPrime (A p) p.asIdeal]
    [∀ p, IsDomain (A p)] [∀ p, IsDiscreteValuationRing (A p)]
    {E F : Type u} [Field E] [Field F] [Algebra R E] [IsFractionRing R E]
    [Algebra S F] [∀ p, Algebra (A p) F] [∀ p, IsScalarTower S (A p) F]
    (g : E →+* F) (hg : Function.Bijective g)
    (hi : Function.Injective (algebraMap S F))
    (hc : ∀ r, algebraMap S F (algebraMap R S r) = g (algebraMap R E r))
    (I : Ideal R) (hI : I ≠ ⊥) (hp : I ≠ ⊤)

omit [IsDomain R] [∀ p, IsScalarTower S (A p) F] [∀ p, Algebra (A p) F] in
include R A hi in
theorem dedekind_of_branch_localizations : IsDedekindDomain S := by
  have := finite_maximalSpectrum_of_moduleFinite_of_isLocalRing R S
  have : IsDomain S := Function.Injective.isDomain _ hi
  have (P : Ideal S) [hP : P.IsMaximal] : IsLocalization.AtPrime (A ⟨P, hP⟩) P :=
    inferInstanceAs (IsLocalization.AtPrime (A ⟨P, hP⟩) (MaximalSpectrum.mk P hP).asIdeal)
  have : IsPrincipalIdealRing S :=
    isPrincipalIdealRing_of_isPrincipalIdealRing_isLocalization_maximal
      (R := S) (fun P hP => A ⟨P, hP⟩) (fun _ _ => inferInstance)
  infer_instance

include hg hi hc hI hp in
theorem exists_common_symbol_depth_of_equiv (d : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (a : Fin d → Eˣ) (i : Fin d),
      (∀ p, Units.map g.toMonoidHom (a i) ∈ principal F (maximalIdeal (A p) ^ N)) →
        symbol a ∈ fractionCongruence E I d := by
  have := dedekind_of_branch_localizations (R := R) S A hi
  let := (g.comp (algebraMap R E)).toAlgebra
  have : IsScalarTower R S F := IsScalarTower.of_algebraMap_eq fun r => (hc r).symm
  let e : E ≃ₐ[R] F :=
    AlgEquiv.ofBijective ({ g with commutes' := fun _ => rfl } : E →ₐ[R] F) hg
  have : IsFractionRing R F := IsFractionRing.of_algEquiv e
  have : FaithfulSMul S F := (faithfulSMul_iff_algebraMap_injective S F).mpr hi
  have : IsFractionRing S F := by
    apply IsFractionRing.of_field
    intro z
    obtain ⟨r, s, _, rfl⟩ := IsFractionRing.div_surjective R z
    exact ⟨algebraMap R S r, algebraMap R S s,
      by rw [IsScalarTower.algebraMap_apply R S F r, IsScalarTower.algebraMap_apply R S F s]⟩
  obtain ⟨N, hN, h⟩ := exists_common_symbol_depth S A F I hI hp d
  refine ⟨N, hN, fun a i ha => ?_⟩
  obtain ⟨b, hb, he⟩ := h (Units.map g.toMonoidHom ∘ a) i ha
  refine ⟨b, hb, ?_⟩
  apply (Scheme.Nisnevich.MilnorSupport.map_bijective d g hg).injective
  rw [← AddMonoidHom.comp_apply, ← map_comp, map_symbol]
  exact he

end Modification

end AlgebraicGeometry.RingMilnor
