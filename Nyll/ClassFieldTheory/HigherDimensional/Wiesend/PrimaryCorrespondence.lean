/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.EtaleDescent
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FibrationImage
public import Nyll.ProCGroups.Abelian.PrimaryOpen
public import Nyll.ProCGroups.Abelian.FiniteCharacterRange

/-! # From individual primary characters to arbitrary open subgroups -/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p]
    [QuasiCompact p] [IsSeparated p] {z : Spec (.of Ω) ⟶ X}

local notation "T" => AddCircle (1 : ℚ)

/-- The prime can vary and no uniform bound on the character order
is included. The character is continuous for the discrete topology. -/
def PrimaryTrivial : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → ∀ χ : Classes p →+ T,
    IsPrimaryCharacter ℓ χ → @Continuous (Classes p) T _ ⊥ χ → EtaleTrivial p χ

variable {p}

/-- A single open-image curve makes the closure of the reciprocity
image of each open subgroup of nonzero degree open. -/
theorem HasOpenCurve.isOpen_closure (h : HasOpenCurve p z)
    (H : OpenAddSubgroup (Classes p)) (hh : H.toAddSubgroup.map (degree p) ≠ ⊥) :
    IsOpen ((H.toAddSubgroup.map (reciprocity p z)).topologicalClosure :
      Set (Additive (TopologicalAbelianization π₁ᵉᵗ(z)))) := by
  obtain ⟨C, L, _, _, a, ho⟩ := h
  let u := push C.base p C.inclusion C.inclusion_base
  let v := abelianFundamentalGroupHom a C.inclusion z
  let f := QuotientAddGroup.mk' H.toAddSubgroup
  have ht := quotient_torsion p H.toAddSubgroup H.isOpen hh
  have hd : (H.toAddSubgroup.comap u).map (degree C.base) ≠ ⊥ := by
    have he : H.toAddSubgroup.comap u = (f.comp u).ker := by
      ext x
      exact (QuotientAddGroup.eq_zero_iff (N := H.toAddSubgroup) (u x)).symm
    rw [he]
    exact character_degree_ne_bot ht _
  have : T2Space (Additive (TopologicalAbelianization π₁ᵉᵗ(z))) :=
    (inferInstance : T2Space (TopologicalAbelianization π₁ᵉᵗ(z)))
  let K := OpenAddSubgroup.comap u (continuous_push _ _ _ _) H
  exact isOpen_closure_map_of_open_range _ _ (reciprocity C.base a) u
    v.toMonoidHom.toAdditive (dense_reciprocity C.base a) v.continuous ho
    (fun b => Additive.toMul.injective
      (reciprocity_push C.base p C.inclusion C.inclusion_base a z b).symm)
    (GeometricSequence.openCorrespondence C.base a (curve_geometricSequence C.base a) K hd)

/-- Combining the primary cases does not require a bound valid
simultaneously at infinitely many primes. -/
theorem HasOpenCurve.openCorrespondence (h : HasOpenCurve p z) (ht : PrimaryTrivial p) :
    OpenCorrespondence p z := by
  intro H hH
  apply corresponds_of_primary _ _ (dense_reciprocity p z) H.isOpen (h.isOpen_closure H hH)
  intro ℓ hℓ χ hχ hc
  let : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  have hi := interpolates_of_etaleTrivial p isAddTorsion_rationalCircle χ hc (ht ℓ hℓ χ hχ hc)
  exact (hi.extension hc z).exists

end HigherDimensionalClassFieldTheory.Wiesend
