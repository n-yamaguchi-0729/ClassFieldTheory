/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Image

/-! # Reciprocity on the kernel of degree -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ClassFormation LocalClassFieldTheory

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (z : Spec (.of Ω) ⟶ X)

local notation "κ" => AlgebraicClosure k
local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "ρ" => AddMonoidHom.toMultiplicativeLeft (reciprocity p z)
local notation "d" => AddMonoidHom.toMultiplicative (ChowZero.degree p)

/-- Restrict reciprocity to the kernel of degree, with codomain the kernel
of the structural homomorphism on the abelianized fundamental group. -/
def degreeZeroReciprocity : Multiplicative (ChowZero.degree p).ker →*
    (abelianArithmetic k κ p z).toMonoidHom.ker :=
  ((ρ).comp (ChowZero.degree p).ker.subtype.toMultiplicative).codRestrict _
    fun a ↦ (degree_zero_iff p z a.toAdd.val).mp a.toAdd.property

/-- The restricted map retains the original Frobenius products. -/
theorem degreeZeroReciprocity_val (a : (ChowZero.degree p).ker) :
    (degreeZeroReciprocity p z (Multiplicative.ofAdd a)).val =
      (reciprocity p z a.val).toMul := rfl

/-- Injectivity is already a degree-zero question. -/
theorem reciprocity_injective_iff :
    Function.Injective (reciprocity p z) ↔ Function.Injective (degreeZeroReciprocity p z) := by
  constructor
  · intro hi a b h
    apply Multiplicative.ext
    apply Subtype.ext
    apply hi
    exact Additive.toMul.injective (congrArg Subtype.val h)
  · intro hi
    apply (injective_iff_map_eq_zero (reciprocity p z)).mpr
    intro a h
    let b : (ChowZero.degree p).ker := ⟨a, reciprocity_ker_le_degree_ker p z h⟩
    have hb : degreeZeroReciprocity p z (Multiplicative.ofAdd b) = 1 := by
      apply Subtype.ext
      rw [degreeZeroReciprocity_val]
      exact congrArg Additive.toMul h
    have he := hi (hb.trans (map_one (degreeZeroReciprocity p z)).symm)
    exact congrArg (fun x ↦ (Multiplicative.toAdd x).val) he

/-- The integral-fibre argument at zero gives surjectivity directly. -/
theorem degreeZeroReciprocity_surjective [Finite (ChowZero.degree p).ker] (hd : DenseRange ρ) :
    Function.Surjective (degreeZeroReciprocity p z) := by
  intro g
  have hg : abelianArithmetic k κ p z g.val = frobeniusPowers k (Multiplicative.ofAdd 0) :=
    g.property.trans (map_one (frobeniusPowers k)).symm
  obtain ⟨a, ha, he⟩ := (exists_reciprocity_iff p z hd g.val 0).mpr hg
  exact ⟨Multiplicative.ofAdd ⟨a, ha⟩, Subtype.ext he⟩

/-- The structural kernel is finite once the degree-zero Chow group is
finite and the image of reciprocity is dense. -/
theorem finite_arithmetic_ker [Finite (ChowZero.degree p).ker] (hd : DenseRange ρ) :
    Finite (abelianArithmetic k κ p z).toMonoidHom.ker :=
  Finite.of_surjective _ (degreeZeroReciprocity_surjective p z hd)

end HigherDimensionalClassFieldTheory
