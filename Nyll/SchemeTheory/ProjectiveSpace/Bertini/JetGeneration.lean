/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Square
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingSectionsCotangent
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingSystemFiniteness
public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingFamilyDivisorsOnX
public import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierStalk.VanishingIdealStalk
public import StacksFrontier.AlgebraicGeometry.Morphisms.Smooth.ZeroSchemeStalkRegular
public import StacksFrontier.AlgebraicGeometry.Variety.Smooth.StalkDepthTwo

/-! # Generating individual first jets along a finite reduced subscheme -/

public section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open Stacks.Ample Stacks.ImmersionEvaluationSurjective
open scoped Stacks.ModuleStalk

namespace Stacks.SectionsVanishingOnSubscheme

variable {X : Scheme.{u}}

/-- A finite set of closed points admits a closed subscheme with maximal
ideal stalk at each prescribed point. -/
theorem exists_idealSheafData_of_finite_closed {S : Set X} (hS : S.Finite)
    (hc : ∀ x ∈ S, IsClosed ({x} : Set X)) :
    ∃ I : X.IdealSheafData, (I.support : Set X) = S ∧
      ∀ x ∈ S, IdealSheafData.stalk I x = IsLocalRing.maximalIdeal (X.presheaf.stalk x) := by
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨⊤, rfl, fun _ h => False.elim h⟩
  | @insert a s ha _ ih =>
    obtain ⟨I, hI, hst⟩ := ih (fun x hx ↦ hc x (Set.mem_insert_of_mem _ hx))
    let J := Scheme.IdealSheafData.vanishingIdeal (⟨{a}, hc a (Set.mem_insert _ _)⟩ : Closeds X)
    have hJ : (J.support : Set X) = {a} := Scheme.IdealSheafData.coe_support_vanishingIdeal _
    refine ⟨J * I, ?_, ?_⟩
    · rw [Scheme.IdealSheafData.support_mul, Closeds.coe_sup, hI, hJ, Set.singleton_union]
    intro x hx
    rw [IdealSheafData.stalk_mul]
    rcases hx with rfl | hx
    · have h : x ∉ I.support := by rw [← SetLike.mem_coe, hI]; exact ha
      rw [(IdealSheafData.stalk_eq_top_iff_notMem_support I x).mpr h, Ideal.mul_top]
      exact IdealSheafData.stalk_vanishingIdeal_singleton _ _
    have h : x ∉ J.support := by
      rw [← SetLike.mem_coe, hJ, Set.mem_singleton_iff]
      rintro rfl
      exact ha hx
    rw [(IdealSheafData.stalk_eq_top_iff_notMem_support J x).mpr h, Ideal.top_mul, hst x hx]

private theorem maximalSmul_not_le_maximalSqSmul
    (M : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    (x : X) [IsNoetherianRing (X.presheaf.stalk x)]
    (hd : ringKrullDim (X.presheaf.stalk x) ≠ 0) :
    ¬ Stacks.ModuleStalk.maximalSmul M x ≤ maximalSqSmul M x := by
  obtain ⟨U, eU, _, hxU, _⟩ := Stacks.Chow.exists_affine_frame_subset X M x ⊤ trivial
  let t := Stacks.Divisors.frameTrivialization eU
  intro h
  apply (IsLocalRing.maximalIdeal_sq_lt_of_ringKrullDim_ne_zero hd).not_ge
  rw [← Submodule.map_le_map_iff_of_injective (Stacks.StalkJet.stalkEquiv t hxU).injective]
  have he (I : Ideal (X.presheaf.stalk x)) :
      Submodule.map (Stacks.StalkJet.stalkEquiv t hxU).toLinearMap I = I • ⊤ := by
    simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using
      Stacks.StalkJet.map_stalkEquiv_smul_top t hxU I
  rw [he, he]
  exact h

/-- All large powers of an ample line bundle admit sections vanishing on the prescribed
subscheme with a nonzero first jet at any one of the specified points. -/
theorem exists_bound_nonzero_jet (k : Type u) [Field k] (f : X ⟶ Spec (.of k))
    [IsProper f] [IrreducibleSpace X] (hd : topologicalKrullDim X ≠ 0)
    (L : X.Modules) [IsInvertibleModule X L] (hL : IsAmple X L)
    (I : X.IdealSheafData) {S : Set X} (hS : S.Finite)
    (hc : ∀ x ∈ S, IsClosed ({x} : Set X))
    (hst : ∀ x ∈ S, IdealSheafData.stalk I x = IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    ∃ n₀ : ℤ, ∀ n : ℤ, n₀ ≤ n → ∀ x ∈ S, ∃ v : vanishingSections k f I L n,
      ((tensorPowModule X L n).presheaf.Γgerm x).hom v.val ∉
        maximalSqSmul (tensorPowModule X L n) x := by
  let _ := hS.fintype
  choose m hm using fun x : S ↦
    exists_bound_span_germ_vanishingSections_eq_maximalSmul k f L hL I x (hst x x.property)
  obtain ⟨N, hN⟩ := (Set.finite_range m).bddAbove
  refine ⟨N, ?_⟩
  intro n hn x hx
  have hdim := (topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X f x).trans
    (topologicalKrullDimAt_eq_krullDimOfRing_stalk k X f x (hc x hx))
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (tensorPowModule X L n) := (familyDivisorsOnX k f I (L := L) n).isInvertible
  by_contra! hall
  apply maximalSmul_not_le_maximalSqSmul (tensorPowModule X L n) x (hdim.symm ▸ hd)
  rw [← hm ⟨x, hx⟩ n ((hN (Set.mem_range_self _)).trans hn), Submodule.span_le]
  rintro _ ⟨v, rfl⟩
  exact hall v

end Stacks.SectionsVanishingOnSubscheme
