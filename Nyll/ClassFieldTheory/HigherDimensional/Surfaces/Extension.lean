/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Surfaces.Exponent
public import Nyll.ClassFieldTheory.HigherDimensional.Characters.Interpolation

/-! # Extension of Frobenius interpolation across the boundary -/

public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Surfaces

local notation "T" => AddCircle (1 : ℚ)
local notation "M" => Multiplicative T

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X U : Scheme.{u}} [IsIntegral U] {p : X ⟶ Spec (.of k)} [IsProper p]
    (χ : ChowZero p →+ T) (j : U ⟶ X) {z : Spec (.of Ω) ⟶ U}
    {G : Type v} [Group G] [TopologicalSpace G] (δ : π₁ᵉᵗ(z) →ₜ* G)

variable [Smooth p] [GeometricallyIntegral p] (hp : IsProjectiveMorphism p)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    [IsOpenImmersion j] (hD : Dense (fieldFrobeniusElements z))

include hp hd hD

/-- A Chow character is determined by the values of points of a nonempty open
having dense Frobenius elements. -/
theorem eq_of_fieldPoint_comp (χ' : ChowZero p →+ T)
    (he : ∀ {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ U),
      χ (ChowZero.fieldPoint p (x ≫ j)) = χ' (ChowZero.fieldPoint p (x ≫ j))) :
    χ = χ' := by
  let f : π₁ᵉᵗ(z) →ₜ* Unit := 1
  have hf : Function.Surjective f := fun b ↦ ⟨1, Subsingleton.elim _ b⟩
  ext a
  have h := nsmul_eq_zero_of_fibre (χ - χ') j f hp hd hD hf 1 1 (by
    intro E _ _ x _ _ _
    rw [one_smul, AddMonoidHom.sub_apply, he x, sub_self]) a
  rw [Nat.card_unique, mul_one, one_smul, AddMonoidHom.sub_apply] at h
  exact sub_eq_zero.mp h

variable [IsIntegral X]

/-- Interpolation by a character already defined on the whole surface can be
verified on an open. The base point on the open can be replaced afterwards. -/
theorem interpolation_of_open (φ : π₁ᵉᵗ(z ≫ j) →* M)
    (hc : @Continuous π₁ᵉᵗ(z ≫ j) M _ ⊥ φ)
    (he : ∀ {E : Type u} [Field E] [Finite E] {x : Spec (.of E) ⟶ U} {g : π₁ᵉᵗ(z)},
      IsFieldFrobenius z x g → (φ (fundamentalGroupHom j z g)).toAdd =
        χ (ChowZero.fieldPoint p (x ≫ j)))
    {D : Type u} [Field D] [Finite D] {y : Spec (.of D) ⟶ X}
    {a : π₁ᵉᵗ(z ≫ j)} (ha : IsFieldFrobenius (z ≫ j) y a) :
    (φ a).toAdd = χ (ChowZero.fieldPoint p y) := by
  let : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  let f : π₁ᵉᵗ(z ≫ j) →ₜ* M := ⟨φ, hc⟩
  let ψ := (TopologicalAbelianization.lift f).toMonoidHom.toAdditiveLeft
  let χ' := ψ.comp (reciprocity p (z ≫ j))
  have hv {E : Type u} [Field E] [Finite E] {x : Spec (.of E) ⟶ X}
      {g : π₁ᵉᵗ(z ≫ j)} (hg : IsFieldFrobenius (z ≫ j) x g) :
      χ' (ChowZero.fieldPoint p x) = (φ g).toAdd := by
    unfold χ'
    rw [AddMonoidHom.comp_apply, reciprocity_fieldPoint, ← hg.abelian]
    rfl
  have hχ : χ = χ' := by
    apply eq_of_fieldPoint_comp χ j hp hd hD
    intro E _ _ x
    obtain ⟨g, hg⟩ := exists_fieldFrobenius z x
    exact (he hg).symm.trans (hv (hg.map j)).symm
  exact (hv ha).symm.trans (DFunLike.congr_fun hχ.symm _)

end HigherDimensionalClassFieldTheory.Surfaces
