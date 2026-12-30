/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Torsion
public import Nyll.SchemeTheory.Cycles.Zero.DegreeSplitting

/-! # All signed degree fibres of reciprocity -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ClassFormation LocalClassFieldTheory

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] {p : X ⟶ Spec (.of k)} [IsProper p]
    {z : Spec (.of Ω) ⟶ X}

local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)

namespace IsClassFieldTheory

variable (h : IsClassFieldTheory p z) {b : ChowZero p} (hb : ChowZero.degree p b = 1)

/-- Translate a class of prescribed degree by a fixed degree-one class and
take the Artin symbol. This parameterizes each fibre by the intrinsic torsion
subgroup of the abelianized fundamental group. -/
def degreeFiberTorsionEquiv (n : ℤ) :
    {a : ChowZero p // ChowZero.degree p a = n} ≃ CommGroup.torsion G :=
  (ChowZero.degreeFiberEquiv hb n).symm.trans
    (Multiplicative.ofAdd.trans h.torsionEquiv.toEquiv)

/-- The formula is the Artin symbol divided by the corresponding power of
the chosen Frobenius lift. It applies to negative degrees as well. -/
theorem degreeFiberTorsionEquiv_val (n : ℤ) (a : {a : ChowZero p // ChowZero.degree p a = n}) :
    (h.degreeFiberTorsionEquiv hb n a).val =
      (reciprocity p z a.val).toMul / (reciprocity p z b).toMul ^ n := by
  change (reciprocity p z (a.val - ChowZero.degree p a.val • b)).toMul = _
  rw [a.property, map_sub, map_zsmul, toMul_sub, toMul_zsmul]

include h in
/-- The class of a prescribed profinite Frobenius product has a unique lift
of signed degree `n` exactly when its arithmetic degree is `n`. -/
theorem existsUnique_iff_profiniteDegree (g : G) (n : ℤ) :
    (∃! a : ChowZero p, ChowZero.degree p a = n ∧ (reciprocity p z a).toMul = g) ↔
      (profiniteDegree p z g).toAdd = (n : ZHat) := by
  have := h.finite
  rw [profiniteDegree_eq_intCast, ← exists_reciprocity_iff p z h.dense g n]
  refine ⟨ExistsUnique.exists, ?_⟩
  rintro ⟨a, ha, he⟩
  exact ⟨a, ⟨ha, he⟩, fun b hb ↦ h.injective (Additive.toMul.injective (hb.2.trans he.symm))⟩

end IsClassFieldTheory

end HigherDimensionalClassFieldTheory
