/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Functoriality
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.ProfiniteDegree

/-! # Profinite degree on the image of reciprocity -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ClassFormation LocalClassFieldTheory

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (z : Spec (.of Ω) ⟶ X)

local notation "κ" => AlgebraicClosure k

/-- Reciprocity intertwines the ordinary degree and the profinite degree. -/
theorem profiniteDegree_reciprocity (a : ChowZero p) :
    (profiniteDegree p z (reciprocity p z a).toMul).toAdd = (ChowZero.degree p a : ZHat) := by
  let := Fintype.ofFinite k
  exact (profiniteDegree_eq_intCast p z _ _).mpr (reciprocity_degree p z κ a)

/-- Two representatives of the same Frobenius product have the same integer degree. -/
theorem degree_eq_of_reciprocity_eq {a b : ChowZero p}
    (h : reciprocity p z a = reciprocity p z b) : ChowZero.degree p a = ChowZero.degree p b := by
  apply zHat_intCast_injective
  rw [← profiniteDegree_reciprocity p z, ← profiniteDegree_reciprocity p z, h]

/-- The kernel of reciprocity is contained in degree zero. -/
theorem reciprocity_ker_le_degree_ker :
    (reciprocity p z).ker ≤ (ChowZero.degree p).ker := by
  intro a ha
  have h : reciprocity p z a = 0 := ha
  exact (degree_eq_of_reciprocity_eq p z (h.trans (map_zero (reciprocity p z)).symm)).trans
    (map_zero _)

/-- Degree zero is detected by the arithmetic projection of the reciprocity class. -/
theorem degree_zero_iff (a : ChowZero p) :
    ChowZero.degree p a = 0 ↔ abelianArithmetic k κ p z (reciprocity p z a).toMul = 1 := by
  rw [← zHat_intCast_injective.eq_iff, ← profiniteDegree_reciprocity p z,
    profiniteDegree_eq_intCast, ofAdd_zero, map_one]

end HigherDimensionalClassFieldTheory
