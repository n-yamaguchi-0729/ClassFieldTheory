/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ComponentEquiv

/-! # Integral-degree tests and inversion of Wiesend reciprocity -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ClassFormation

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}}

variable [IsIntegral X] {p : X ⟶ Spec (.of k)} [Smooth p] {z : Spec (.of Ω) ⟶ X}

local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "ρ" => reciprocity p z

namespace ComponentSequence

variable (h : ComponentSequence p z)

section Image

include h

/-- An element of the abelian fundamental group occurs precisely when its profinite
degree is an ordinary signed integer. -/
theorem mem_range (g : Additive G) :
    g ∈ (ρ).range ↔ ∃ n : ℤ, (profiniteDegree p z g.toMul).toAdd = (n : ZHat) := by
  change g ∈ Set.range ρ ↔ _
  rw [← h.exact g, degreeObstruction, AddMonoidHom.comp_apply, degreeModInt_eq_zero_iff]
  exact exists_congr fun _ => eq_comm

/-- The integral-degree condition expressed directly in the Galois group of the base. -/
theorem mem_range_iff_frobenius (g : G) :
    Additive.ofMul g ∈ (ρ).range ↔
      abelianArithmetic k (AlgebraicClosure k) p z g ∈ (frobeniusPowers k).range := by
  rw [h.mem_range]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨Multiplicative.ofAdd n, ((profiniteDegree_eq_intCast p z g n).mp hn).symm⟩
  · rintro ⟨n, hn⟩
    exact ⟨n.toAdd, (profiniteDegree_eq_intCast p z g _).mpr hn.symm⟩

/-- A prescribed signed degree, including when the full field of constants is larger
than the given base field. -/
theorem exists_reciprocity_iff (g : G) (n : ℤ) :
    (∃ a : Classes p, degree p a = n ∧ (ρ a).toMul = g) ↔
      abelianArithmetic k (AlgebraicClosure k) p z g =
        frobeniusPowers k (Multiplicative.ofAdd n) := by
  rw [← profiniteDegree_eq_intCast p z]
  constructor
  · rintro ⟨a, rfl, rfl⟩
    exact profiniteDegree_reciprocity p z a
  · intro hn
    obtain ⟨a, ha⟩ := (h.mem_range (Additive.ofMul g)).mpr ⟨n, hn⟩
    have e : (ρ a).toMul = g := congrArg Additive.toMul ha
    refine ⟨a, zHat_intCast_injective ?_, e⟩
    rw [← profiniteDegree_reciprocity p z, e, hn]

/-- Equality of Frobenius products is equality modulo the connected component. -/
theorem reciprocity_eq_iff (a b : Classes p) :
    ρ a = ρ b ↔ (QuotientAddGroup.mk a : SeparatedClasses p) = QuotientAddGroup.mk b := by
  rw [QuotientAddGroup.eq, ← h.kernel, AddMonoidHom.mem_ker, map_add, map_neg,
    neg_add_eq_zero]

end Image

/-- The full separated class is recovered uniquely from the reciprocity image.
Here the isomorphism is algebraic, as the range carries a profinite subspace topology. -/
def rangeEquiv : SeparatedClasses p ≃+ (ρ).range :=
  (QuotientAddGroup.quotientAddEquivOfEq h.kernel.symm).trans
    (QuotientAddGroup.quotientKerEquivRange ρ)

@[simp]
theorem rangeEquiv_mk (a : Classes p) :
    (h.rangeEquiv (QuotientAddGroup.mk a)).val = ρ a := rfl

@[simp]
theorem rangeEquiv_symm_reciprocity (a : Classes p) (ha : ρ a ∈ (ρ).range) :
    h.rangeEquiv.symm ⟨ρ a, ha⟩ = QuotientAddGroup.mk a :=
  h.rangeEquiv.symm_apply_eq.mpr (Subtype.ext (h.rangeEquiv_mk a).symm)

theorem rangeEquiv_symm_eq_iff (g : (ρ).range) (a : Classes p) :
    h.rangeEquiv.symm g = QuotientAddGroup.mk a ↔ g.val = ρ a := by
  rw [AddEquiv.symm_apply_eq, ← Subtype.val_inj, h.rangeEquiv_mk]

end ComponentSequence

end HigherDimensionalClassFieldTheory.Wiesend
