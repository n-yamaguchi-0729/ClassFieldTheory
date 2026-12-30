/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.FiniteDetection
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HorizontalFrobenius
import Nyll.ProCGroups.Abelian.DenseFibre
import Nyll.SchemeTheory.Morphisms.ArithmeticDimension

/-! # Bounding an arithmetic character on one Frobenius class -/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

variable {X : Scheme.{u}} [IsIntegral X] [IsAffine X] [IsNormal X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] [IsDominant p]
    (hr : ∀ x : closedPoints X, IsRegularLocalRing (X.presheaf.stalk x.val))

variable {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (φ : Classes p →+ T) (hφ : Continuous φ)
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {G : Type w} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
    {z : Spec (.of Ω) ⟶ X} (δ : π₁ᵉᵗ(z) →ₜ* G) (hs : Function.Surjective δ)

omit [Finite G] in
include hr hφ hs in
/-- One conjugacy class suffices. The same bound works for all cycles
and all local factors of the class group in every positive dimension. -/
theorem nsmul_eq_zero_of_frobenius_fibre (c : G) (r : ℕ)
    (hb : ∀ {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X) (g : π₁ᵉᵗ(z)),
      IsFieldFrobenius z x g → δ g = c → r • φ (fieldClass p x) = 0) (a : Classes p) :
    (Nat.card G * r) • φ a = 0 := by
  obtain ⟨C, hn, ha, hC⟩ := exists_inert_detecting p hr φ hφ δ hs
    (Set.finite_singleton (φ a)) (Set.singleton_subset_iff.mpr ⟨a, rfl⟩)
  let u := push C.base p C.inclusion
  obtain ⟨b, he⟩ := ha (Set.mem_singleton (φ a))
  let w := C.normalized.algClosedPointHom (Classical.arbitrary C.normalized)
  obtain ⟨s⟩ := nonempty_fiber_iso (w ≫ C.inclusion) z
  let f := pullbackQuotient δ C.inclusion w s
  obtain ⟨t, ht'⟩ := hC w s c
  have := dominant_of_nonclosed_integer_image C.base _ hn
  obtain ⟨K, _, _, j, _⟩ := C.base.exists_horizontal_open C.dimension_normalized.le hn
  obtain ⟨ψ, ⟨hψ, hp⟩, _⟩ := (arithmeticSequence_horizontal K j C.base w).extension
    (φ.comp u) (hφ.comp (continuous_push _ _ _))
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
  apply pow_card_mul_eq_one_of_dense_fibre (dense_fieldFrobeniusElements C.base w) f χ t
  rintro v' ⟨E, _, _, x, hx⟩ hvt
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow]
  change r • ψ (Additive.ofMul (TopologicalAbelianization.mk _ v')) = 0
  rw [hx.abelian, ← reciprocity_fieldClass C.base w, ← AddMonoidHom.comp_apply, hp]
  unfold u
  rw [AddMonoidHom.comp_apply, push_fieldClass]
  exact hb _ _ ((hx.map C.inclusion).conjAut z s) (hvt.trans ht')

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
