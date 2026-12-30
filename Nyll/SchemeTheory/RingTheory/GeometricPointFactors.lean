/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.RingTheory.Etale.Field
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.Algebra.Algebra.Pi

/-! # Identifying every factor of a finite étale algebra

Suppose every geometric point of a finite étale algebra is obtained from
a point with values in a fixed separable extension, and this latter point
distinguishes all embeddings of the extension. Then the algebra is a product
of copies of that extension. This criterion applies to fibres of Galois covers.
-/

public section

universe u v w z

open Module

namespace Algebra.FormallyEtale

variable {K : Type v} [Field K] {L : Type w} [Field L] [Algebra K L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]
    {Ω : Type z} [Field Ω] [Algebra K Ω] [IsAlgClosed Ω]

/-- For a separable field, distinguishing the embeddings detects surjectivity. -/
theorem surjective_of_precomp_injective {F : Type*} [Field F] [Algebra K F]
    [FiniteDimensional K F] (a : F →ₐ[K] L)
    (h : Function.Injective fun s : L →ₐ[K] Ω => s.comp a) :
    Function.Surjective a := by
  have hdim : finrank K F = finrank K L := by
    refine le_antisymm (LinearMap.finrank_le_finrank_of_injective
      (f := a.toLinearMap) a.injective) ?_
    rw [← Field.finSepDegree_eq_finrank_of_isSeparable K L,
      Field.finSepDegree_eq_of_isAlgClosed K L Ω]
    exact (Nat.card_le_card_of_injective _ h).trans (card_algHom_le_finrank K F Ω)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := a.toLinearMap)).mp a.injective

variable (K L Ω) (A : Type u) [CommRing A] [Algebra K A]
    [Module.Finite K A] [FormallyEtale K A]

theorem exists_equiv_pi_of_geometric_points
    (h : ∀ t : A →ₐ[K] Ω, ∃ (φ : A →ₐ[K] L) (s : L →ₐ[K] Ω),
      s.comp φ = t ∧ Function.Injective (fun r : L →ₐ[K] Ω => r.comp φ)) :
    ∃ (ι : Type u) (_ : Fintype ι), Nonempty (A ≃ₐ[K] (ι → L)) := by
  classical
  obtain ⟨ι, _, F, _, _, e, _⟩ :=
    (iff_exists_algEquiv_prod K A).mp (inferInstance : FormallyEtale K A)
  suffices ∀ i, Nonempty (F i ≃ₐ[K] L) from
    ⟨ι, Fintype.ofFinite ι, ⟨e.trans (AlgEquiv.piCongrRight fun i => (this i).some)⟩⟩
  intro i
  let p := (Pi.evalAlgHom K F i).comp e.toAlgHom
  have hp : Function.Surjective p :=
    (Function.surjective_eval (β := F) i).comp e.surjective
  have : Module.Finite K (F i) := Module.Finite.of_surjective p.toLinearMap hp
  let b : F i →ₐ[K] Ω := IsAlgClosed.lift
  obtain ⟨φ, s, hs, hi⟩ := h (b.comp p)
  have hk : p.ker ≤ φ.ker := by
    intro x hx
    change p x = 0 at hx
    change φ x = 0
    apply s.injective
    change (s.comp φ) x = s 0
    rw [hs, AlgHom.comp_apply, hx, map_zero, map_zero]
  let a := p.liftOfSurjective hp φ hk
  have ha : a.comp p = φ := AlgHom.liftOfSurjective_comp p hp φ hk
  refine ⟨AlgEquiv.ofBijective a ⟨a.injective,
    surjective_of_precomp_injective (Ω := Ω) a ?_⟩⟩
  intro r t he
  apply hi
  rw [← ha]
  exact congrArg (fun f : F i →ₐ[K] Ω => f.comp p) he

end Algebra.FormallyEtale
