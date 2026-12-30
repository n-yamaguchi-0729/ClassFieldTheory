/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module


public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.SpecializedRestriction
public import Nyll.SchemeTheory.Morphisms.FiniteFieldAffineOpen

/-! # Smooth members through a prescribed finite set over a finite field -/

public section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace
open Stacks.Ample Stacks.Bertini Stacks.ImmersionEvaluationSurjective

namespace Stacks.SectionsVanishingOnSubscheme

/-- A linear system generating an immersion off a finite set of base points
and generating a nonzero first jet at each of them admits a smooth member
over a finite extension of degree coprime to any prescribed positive integer. -/
theorem exists_smooth_nonzero_coprime_through (k : Type u) [Field k] [Finite k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [sm : Smooth f] [pr : IsProper f] [gi : GeometricallyIntegral f]
    (I : X.IdealSheafData) {L : X.Modules} [IsInvertibleModule X L] (n : ℤ)
    (hgen : GeneratesOffSupport k f I L n)
    (himm : ∀ (N : ℕ) (b : Module.Basis (Fin (N + 1)) k (vanishingSections k f I L n)),
      IsImmersion (toProjectiveSpaceOfVanishingSections k f b hgen))
    (hS : (I.support : Set X).Finite) (hne : (I.support : Set X).Nonempty)
    (hc : ∀ x ∈ I.support, IsClosed ({x} : Set X))
    (hj : ∀ x ∈ I.support, ∃ v : vanishingSections k f I L n,
      ((tensorPowModule X L n).presheaf.Γgerm x).hom v.val ∉
        maximalSqSmul (tensorPowModule X L n) x)
    (m : ℕ) (hm : 0 < m) :
    let D := familyDivisorsOnX k f I (L := L) n
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra k K),
      Nat.Coprime (Module.finrank k K) m ∧
      ∃ a : Fin (Module.finrank k (vanishingSections k f I L n)) → K,
        D.specializedSection K a ≠ 0 ∧
        Smooth ((D.specializedDivisor K a).subschemeι ≫ D.baseChangeToSpec K) := by
  intro D
  have : Nontrivial (vanishingSections k f I L n) := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨v, hv⟩ := hj x hx
    refine ⟨⟨v, 0, fun he ↦ hv ?_⟩⟩
    rw [he]
    change ((tensorPowModule X L n).presheaf.Γgerm x).hom 0 ∈ maximalSqSmul _ _
    rw [map_zero]
    exact Submodule.zero_mem _
  obtain ⟨N, hN⟩ : ∃ N : ℕ, Module.finrank k (vanishingSections k f I L n) = N + 1 :=
    Nat.exists_eq_succ_of_ne_zero Module.finrank_pos.ne'
  let b := (Module.finBasis k (vanishingSections k f I L n)).reindex (finCongr hN)
  obtain ⟨U, hu, hsm⟩ := forGeneral_smooth_specializedDivisor_of_generatesOffSupport
    k f I n inferInstance b hgen (himm N b)
  have : Smooth D.toBase := sm
  have : IsProper D.toBase := pr
  have : GeometricallyIntegral D.toBase := gi
  have : Finite D.k := (inferInstance : Finite k)
  obtain ⟨W, hw, hle, hwgood⟩ :=
    D.exists_open_smooth_above_finite hS hne hc hj
  let U' : D.parameterBase.Opens := U
  have : IrreducibleSpace D.parameterBase := D.irreducibleSpace_parameterBase
  have he : (U' ⊓ W : D.parameterBase.Opens).carrier.Nonempty :=
    nonempty_preirreducible_inter U'.isOpen W.isOpen hu hw
  obtain ⟨K, fld, fin, alg, _, cop, v, hv⟩ :=
    AffineSpace.exists_vector_mem_open_coprime (U' ⊓ W) he m 0 hm
  let a : Fin (Module.finrank D.k D.V) → K := fun i ↦ v (ULift.up i)
  have ha : ∀ t : Spec (.of K), D.parameterPoint a t ∈ U' ⊓ W := hv
  refine ⟨K, fld, fin, alg, cop, a,
    D.specializedSection_ne_zero_of_mem_nonzeroFibreOpen K a (fun t ↦ hle (ha t).2), ?_⟩
  let _ : Algebra k K := alg
  refine smooth_specializedDivisor_of_smooth_restriction k f I (L := L) n K a
    W hwgood (fun t ↦ (ha t).2) ?_
  let _ : Algebra (familyDivisors k f I (L := L) n).k K := alg
  exact hsm K a (fun t ↦ (ha t).1) a rfl

end Stacks.SectionsVanishingOnSubscheme
