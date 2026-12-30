/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.Basic

/-! # From pointwise bounds to an exponent on every curve -/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {Ω k : Type u} [Field Ω] [IsSepClosed Ω] [Field k] [Finite k]
    {X : Scheme.{u}} [IsIntegral X] {z : Spec (.of Ω) ⟶ X}

/-- A common exponent at the finite-field-valued points annihilates the
whole quotient. This statement does not require commutativity. -/
theorem pow_mem_of_frobenius (hd : Dense (fieldFrobeniusElements z))
    (N : OpenNormalSubgroup π₁ᵉᵗ(z)) (n : ℕ)
    (h : ∀ g ∈ fieldFrobeniusElements z, g ^ n ∈ N) (g : π₁ᵉᵗ(z)) : g ^ n ∈ N :=
  closure_minimal (t := (fun a ↦ a ^ n) ⁻¹' (N : Set π₁ᵉᵗ(z))) (fun a ha ↦ h a ha)
    (N.toOpenSubgroup.isClosed.preimage (continuous_id.pow n)) (hd g)

namespace CoveringDatum

variable {p : X ⟶ Spec (.of k)} (D : CoveringDatum p)

/-- All point quotients have order at most `m`. -/
def PointBound (m : ℕ) : Prop :=
  ∀ {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X),
    (D.point x).toSubgroup.index ≤ m

omit [IsIntegral X] in
/-- The factorial of a common bound on point indices is a common
exponent of the curve quotients (the first reduction in §5). -/
theorem curve_pow_mem_of_pointBound [IsSeparated p] [QuasiCompact p]
    {m : ℕ} (hb : D.PointBound m)
    {C : Scheme.{u}} [IsIntegral C] (i : C ⟶ X) [IsFinite i]
    [SmoothOfRelativeDimension 1 (i ≫ p)] (w : Spec (.of Ω) ⟶ C)
    (a : π₁ᵉᵗ(w)) : a ^ m.factorial ∈ D.curve i w := by
  apply pow_mem_of_frobenius (dense_fieldFrobeniusElements_curve (i ≫ p) w)
  rintro g ⟨E, _, _, x, hg⟩
  let := Fintype.ofFinite E
  obtain ⟨s, rfl⟩ := hg.exists_path (SeparableClosure E)
  let M := D.point (x ≫ i)
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic E (SeparableClosure E)
  have : M.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hdiv : M.toSubgroup.index ∣ m.factorial :=
    Nat.dvd_factorial Subgroup.index_pos (hb (x ≫ i))
  have hm : σ ^ m.factorial ∈ M := by
    obtain ⟨b, he⟩ := hdiv
    rw [he, pow_mul]
    exact M.toSubgroup.pow_mem (M.toSubgroup.pow_index_mem σ) b
  rw [← map_pow]
  change σ ^ m.factorial ∈ pointSubgroup (D.curve i w) x s
  rw [D.compat]
  exact hm

end CoveringDatum

end AlgebraicGeometry.FiniteEtale
