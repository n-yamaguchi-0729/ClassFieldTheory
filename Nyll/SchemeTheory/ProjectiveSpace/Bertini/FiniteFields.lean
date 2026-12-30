/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.UniversalComplement
public import Nyll.SchemeTheory.Morphisms.FiniteFieldAffineOpen
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniFieldBaseChangeDescent

/-! # Smooth nonzero members over finite extensions -/

public section

universe u

open CategoryTheory AlgebraicGeometry

namespace Stacks.Bertini.FamilyDivisors

variable (D : FamilyDivisors.{u, u})

/-- Over a finite field the conditions of smoothness and nonvanishing
can be enforced after an extension of degree prime to any prescribed
positive integer. No rational point of the parameter open is needed. -/
theorem exists_smooth_nonzero_coprime [Finite D.k] [Smooth D.toBase] [Nonempty D.X]
    (h : D.Generates)
    (hi : ∀ (r : ℕ) (b : Module.Basis (Fin (r + 1)) D.k D.V),
      D.IsImmersive b (D.generatesBy_basis h b))
    (m : ℕ) (hm : 0 < m) :
    ∃ (K : Type u) (_ : Field K) (_ : Finite K) (_ : Algebra D.k K),
      Nat.Coprime (Module.finrank D.k K) m ∧
      ∃ a : Fin (Module.finrank D.k D.V) → K,
        D.specializedSection K a ≠ 0 ∧
        Smooth ((D.specializedDivisor K a).subschemeι ≫ D.baseChangeToSpec K) := by
  obtain ⟨U, hu, hsm⟩ := D.forGeneral_smooth_specializedDivisor h hi
  obtain ⟨W, hw, hn⟩ := D.exists_open_specializedSection_ne_zero h
    (Nonempty.some inferInstance)
  have := D.irreducibleSpace_parameterBase
  have he : (U ⊓ W : D.parameterBase.Opens).carrier.Nonempty :=
    nonempty_preirreducible_inter U.isOpen W.isOpen hu hw
  obtain ⟨K, fld, fin, alg, _, cop, b, hb⟩ :=
    AffineSpace.exists_vector_mem_open_coprime (U ⊓ W) he m 0 hm
  let a : Fin (Module.finrank D.k D.V) → K := fun i ↦ b (ULift.up i)
  have ha : ∀ t : Spec (.of K), D.parameterPoint a t ∈ U ⊓ W := hb
  exact ⟨K, fld, fin, alg, cop, a,
    hn K a (fun t ↦ (ha t).2), hsm K a (fun t ↦ (ha t).1) a rfl⟩

end Stacks.Bertini.FamilyDivisors
