/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.CoprimeInjectivity
public import Nyll.AlgebraicCurves.Models.ZeroCycles.IntrinsicPush
public import Mathlib.RingTheory.Int.Basic

/-! # Lifting a reciprocity kernel to a closed subscheme -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k L Ω Ω' : Type u} [Field k] [Finite k] [Field L] [Finite L]
    [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
    {X Z : Scheme.{u}} [IsIntegral X] [IsIntegral Z]
    (p : X ⟶ Spec (.of k)) [IsProper p] (x : Spec (.of Ω) ⟶ X)

/-- Transfer of a vanishing Artin symbol to a constant extension, for any
chosen pullback square. The pushed class is multiplied by the square of
the extension degree, regardless of the geometric base points. -/
theorem exists_kernel_push_of_isPullback [Algebra k L]
    (q : Z ⟶ Spec (.of L)) [IsProper q] (z : Spec (.of Ω') ⟶ Z)
    (f : Z ⟶ X) [IsFinite f] (h : IsPullback f q p (ξ k L))
    (a : ZeroCycle X) (ha : artin p x a = 0) :
    ∃ b : ZeroCycle Z, artin q z b = 0 ∧
      ChowZero.intrinsicPush q p f (ChowZero.classOf q b) =
        (Module.finrank k L) ^ 2 • ChowZero.classOf p a := by
  have := ZeroCycle.finite_specMap (k := k) L
  have := LocallyOfFiniteType.jacobsonSpace p
  have := LocallyOfFiniteType.jacobsonSpace q
  have := IsIntegral.of_isIso h.isoPullback.hom
  let y := z ≫ h.isoPullback.hom
  let t := Limits.pullback.snd p (ξ k L)
  obtain ⟨b, hb, he, _⟩ := exists_artin_zero_push_eq_sq_finrank_smul p x L y a ha
  refine ⟨ZeroCycle.push h.isoPullback.inv b, ?_, ?_⟩
  · apply Additive.toMul.injective
    rw [← artin_push t y q z h.isoPullback.inv, hb]
    exact map_one (abelianFundamentalGroupHom y h.isoPullback.inv z)
  · rw [ChowZero.intrinsicPush_classOf, ← AddMonoidHom.comp_apply (ZeroCycle.push f)
      (ZeroCycle.push h.isoPullback.inv), ← ZeroCycle.push_comp]
    simp only [h.isoPullback_inv_fst, he, map_nsmul]

/-- A zero-cycle supported on a closed subscheme lifts with vanishing Artin
symbol when its symbol vanishes downstairs and the induced homomorphism on
abelianized fundamental groups is injective. The equality holds on cycles. -/
theorem exists_kernel_push_of_closedImmersion
    (j : Z ⟶ X) [IsClosedImmersion j] (r : Z ⟶ Spec (.of L)) [IsProper r]
    (z : Spec (.of Ω') ⟶ Z) (hπ : Function.Injective (abelianFundamentalGroupHom z j x))
    (a : ZeroCycle X) (hs : ∀ u ∈ a.support, u.val ∈ Set.range j)
    (ha : artin p x a = 0) :
    let := LocallyOfFiniteType.jacobsonSpace p
    ∃ b : ZeroCycle Z, artin r z b = 0 ∧ ZeroCycle.push j b = a := by
  intro jac
  obtain ⟨b, hb⟩ := ZeroCycle.exists_push_of_support_subset_range j a hs
  refine ⟨b, ?_, hb⟩
  apply Additive.toMul.injective
  apply hπ
  rw [artin_push r z p x, hb, ha]
  exact (map_one (abelianFundamentalGroupHom z j x)).symm

/-- Lifting a kernel class to a Lefschetz section after a field extension.
Coprimality with the order of the class removes the factor from transfer. -/
theorem exists_kernel_push_of_section
    (K : Type u) [Field K] [Finite K] [Algebra k K] [IsIntegral (Limits.pullback p (ξ k K))]
    {E : Type u} [Field E] [IsSepClosed E]
    (y : Spec (.of E) ⟶ Limits.pullback p (ξ k K))
    (j : Z ⟶ Limits.pullback p (ξ k K)) [IsClosedImmersion j]
    (r : Z ⟶ Spec (.of L)) [IsProper r] (z : Spec (.of Ω') ⟶ Z)
    (hπ : Function.Injective (abelianFundamentalGroupHom z j y)) (a : ZeroCycle X)
    (hs : ∀ u ∈ a.support, (Limits.pullback.fst p (ξ k K)) ⁻¹' {u.val} ⊆ Set.range j)
    (ha : artin p x a = 0)
    (hc : Nat.Coprime (Module.finrank k K) (addOrderOf (ChowZero.classOf p a))) :
    let := ZeroCycle.finite_specMap (k := k) K
    ∃ b : ZeroCycle Z, artin r z b = 0 ∧
      ChowZero.intrinsicPush r p (j ≫ Limits.pullback.fst p (ξ k K)) (ChowZero.classOf r b) =
        ChowZero.classOf p a := by
  intro fin
  have := LocallyOfFiniteType.jacobsonSpace p
  let f := Limits.pullback.fst p (ξ k K)
  let q := Limits.pullback.snd p (ξ k K)
  obtain ⟨c, hc', he, hs'⟩ := exists_artin_zero_push_eq_sq_finrank_smul p x K y a ha
  have h : ∀ v ∈ c.support, v.val ∈ Set.range j := by
    intro v hv
    obtain ⟨u, hu, hvu⟩ := hs' v hv
    exact hs u hu hvu
  have := LocallyOfFiniteType.jacobsonSpace q
  obtain ⟨b, hb, hb'⟩ := exists_kernel_push_of_closedImmersion q y j r z hπ c h hc'
  let t := ChowZero.classOf p a
  let n := (Module.finrank k K) ^ 2
  have hu : IsCoprime (n : ℤ) (addOrderOf t : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (hc.pow_left 2)
  obtain ⟨u, v, huv⟩ := hu
  refine ⟨u • b, by rw [map_zsmul, hb, smul_zero], ?_⟩
  rw [ChowZero.intrinsicPush_comp q p f, map_zsmul, map_zsmul, AddMonoidHom.comp_apply,
    ChowZero.intrinsicPush_classOf, hb', ChowZero.intrinsicPush_classOf, he, map_nsmul]
  have ht := congrArg (fun m : ℤ ↦ m • t) huv
  rw [add_zsmul, mul_smul, mul_smul, natCast_zsmul, natCast_zsmul,
    addOrderOf_nsmul_eq_zero, smul_zero, add_zero, one_zsmul] at ht
  exact ht

end HigherDimensionalClassFieldTheory
