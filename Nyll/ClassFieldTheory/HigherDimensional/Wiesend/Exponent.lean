/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CharacterCriterion
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.FiniteDetection
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.GeometricCases
import Nyll.ProCGroups.Abelian.DenseFibre

/-! # Bounding a character by its values in one Frobenius class -/

public section

universe u v w

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p]
    [QuasiCompact p] [IsSeparated p] (hd : 0 < topologicalKrullDim X)
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (φ : Classes p →+ T) (hc : Continuous φ)
    {G : Type w} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    {z : Spec (.of Ω) ⟶ X} (δ : π₁ᵉᵗ(z) →ₜ* G) (hs : Function.Surjective δ)

include hd ht hc hs in
/-- One conjugacy class suffices. The same bound works for all cycles
and all local factors of the class group in every positive dimension. -/
theorem nsmul_eq_zero_of_frobenius_fibre (c : G) (r : ℕ)
    (hb : ∀ {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X) (g : π₁ᵉᵗ(z)),
      IsFieldFrobenius z x g → δ g = c → r • φ (fieldClass p x) = 0) (a : Classes p) :
    (Nat.card G * r) • φ a = 0 := by
  obtain ⟨C, ha, hC⟩ := exists_inert_detecting p φ ht hc hd δ hs
    (Set.finite_singleton (φ a)) (Set.singleton_subset_iff.mpr ⟨a, rfl⟩)
  let u := push C.base p C.inclusion C.inclusion_base
  obtain ⟨b, he⟩ := ha (Set.mem_singleton (φ a))
  let w := C.normalized.algClosedPointHom (Classical.arbitrary C.normalized)
  obtain ⟨s⟩ := nonempty_fiber_iso (w ≫ C.inclusion) z
  let f := pullbackQuotient δ C.inclusion w s
  obtain ⟨t, ht'⟩ := hC w s c
  obtain ⟨ψ, ⟨hψ, hp⟩, _⟩ := (curve_geometricSequence C.base w).openCorrespondence.extension
    ht (φ.comp u) (hc.comp (continuous_push _ _ _ _))
  let v : TopologicalAbelianization π₁ᵉᵗ(w) →ₜ* Multiplicative T :=
    ⟨ψ.toMultiplicativeRight, hψ⟩
  let χ := v.comp (TopologicalAbelianization.mkₜ _)
  obtain ⟨g, hg⟩ := TopologicalAbelianization.surjective_mk _ (reciprocity C.base w b).toMul
  have hval : (χ g).toAdd = φ a := by
    change ψ (Additive.ofMul (TopologicalAbelianization.mk _ g)) = _
    rw [hg]
    change ψ.comp (reciprocity C.base w) b = _
    rw [hp]
    exact he
  rw [← hval, ← toAdd_pow]
  suffices χ g ^ (Nat.card G * r) = 1 from congrArg Multiplicative.toAdd this
  apply pow_card_mul_eq_one_of_dense_fibre (dense_fieldFrobeniusElements_smooth C.base w) f χ t
  rintro v' ⟨E, _, _, x, hx⟩ hvt
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow]
  change r • ψ (Additive.ofMul (TopologicalAbelianization.mk _ v')) = 0
  rw [hx.abelian, ← reciprocity_fieldClass C.base w, ← AddMonoidHom.comp_apply, hp]
  unfold u
  rw [AddMonoidHom.comp_apply, push_fieldClass]
  exact hb _ _ ((hx.map C.inclusion).conjAut z s) (hvt.trans ht')

end HigherDimensionalClassFieldTheory.Wiesend
