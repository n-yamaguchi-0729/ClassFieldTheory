/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Existence
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.DegreeIndex
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Obstruction
import Nyll.SchemeTheory.Normalization.FiniteSeparable

/-! # The geometric sequence and the norm criterion in the projective case

For a proper variety there are no places at infinity on its closed
curves. In this case the class group is the ordinary Chow group of
zero-cycles. We keep the degree over the given finite field, even when
its image is a proper subgroup of ℤ.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale ClassFormation

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (z : Spec (.of Ω) ⟶ X)

variable [Smooth p] (hp : IsProjectiveMorphism p)

include hp

/-- The geometric exact sequence of Kerz–Schmidt 8.2 and 8.3 for smooth
projective integral varieties, without assuming geometric integrality. -/
theorem projective_reciprocity_exact :
    Function.Injective (reciprocity p z) ∧
    Function.Exact (reciprocity p z) (degreeObstruction p z) ∧
    Function.Surjective (degreeObstruction p z) := by
  have h := isClassFieldTheory_integral p hp z
  refine ⟨h.injective, ?_, degreeObstruction_surjective p z⟩
  intro g
  change degreeModInt (profiniteDegree p z g.toMul).toAdd = 0 ↔ _
  rw [degreeModInt_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    have := h.finite
    obtain ⟨a, _, ha⟩ := (exists_reciprocity_iff p z h.dense g.toMul n).mpr
      ((profiniteDegree_eq_intCast p z g.toMul n).mp hn.symm)
    exact ⟨a, Additive.toMul.injective ha⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, (profiniteDegree_reciprocity p z a).symm⟩

/-- On a smooth projective variety the class group is discrete. A subgroup
has finite index exactly when its degree image is nonzero. -/
theorem projective_finite_quotient_iff (H : AddSubgroup (ChowZero p)) :
    Finite (ChowZero p ⧸ H) ↔ H.map (ChowZero.degree p) ≠ ⊥ := by
  let x := X.genericExtensionMorphism (AlgebraicClosure X.functionField)
  have := (isClassFieldTheory_integral p hp x).finite
  obtain ⟨a, ha⟩ := ChowZero.exists_positive_degree p
  have hd : (ChowZero.degree p).range ≠ ⊥ := by
    intro e
    have hm : ChowZero.degree p a ∈ (ChowZero.degree p).range := ⟨a, rfl⟩
    rw [e] at hm
    exact ha.ne' hm
  rw [finite_quotient_iff_degree _ H hd, and_iff_right]
  exact AddSubgroup.index_ne_zero

/-- The norm groups of connected covers, the norm groups of abelian
Galois covers and the subgroups of nonzero degree coincide. -/
theorem projective_norm_iff (H : AddSubgroup (ChowZero p)) :
    ((∃ W : FiniteEtale X, ConnectedSpace W.left ∧ normSubgroup p W = H) ↔
      H.map (ChowZero.degree p) ≠ ⊥) ∧
    ((∃ (W : FiniteEtale X) (_ : IsGalois W) (_ : IsMulCommutative (Aut W)),
      normSubgroup p W = H) ↔ H.map (ChowZero.degree p) ≠ ⊥) := by
  rw [← projective_finite_quotient_iff p hp H]
  have h (hf : Finite (ChowZero p ⧸ H)) := exists_abelianCover_of_finite_index p hp H
  constructor
  · constructor
    · rintro ⟨W, hW, rfl⟩
      exact finite_norm_quotient p hp W
    · intro hf
      obtain ⟨W, _, _, e, _⟩ := h hf
      exact ⟨W, connectedSpace_left_of_isConnected W, e⟩
  · constructor
    · rintro ⟨W, _, _, rfl⟩
      have := connectedSpace_left_of_isConnected W
      exact finite_norm_quotient p hp W
    · intro hf
      obtain ⟨W, hW, hcomm, e, _⟩ := h hf
      exact ⟨W, hW, hcomm, e⟩

end HigherDimensionalClassFieldTheory
