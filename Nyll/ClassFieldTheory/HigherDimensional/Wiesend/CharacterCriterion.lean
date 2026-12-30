/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Interpolation
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenCorrespondence
public import Nyll.ProCGroups.Abelian.CorrespondenceExtension

/-! # The open subgroup correspondence in terms of arbitrary torsion characters -/

public section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] {p : X ⟶ Spec (.of k)} [Smooth p]
    [IsSeparated p] {z : Spec (.of Ω) ⟶ X}
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    {φ : Classes p →+ T}

local notation "A" y:max => Additive (TopologicalAbelianization π₁ᵉᵗ(y))

/-- Interpolation on all field-valued points gives the unique extension of
the original character across reciprocity. -/
theorem Interpolates.extension (h : Interpolates p φ (𝟙 X)) (hφ : Continuous φ)
    (z : Spec (.of Ω) ⟶ X) :
    ∃! ψ : A z →+ T, Continuous ψ ∧ ψ.comp (reciprocity p z) = φ := by
  obtain ⟨ψ, hc, he⟩ := h Ω z
  have he' : ψ.comp (reciprocity p z) = φ := by
    refine continuous_hom_ext p (hc.comp (continuous_reciprocity p z)) hφ ?_
    intro x
    have := p.finite_residueField_of_closed x
    rw [← fieldClass_fromSpecResidueField, AddMonoidHom.comp_apply, reciprocity_fieldClass,
      he, Category.comp_id]
  refine ⟨ψ, ⟨hc, he'⟩, ?_⟩
  rintro f ⟨hf, hf'⟩
  exact DFunLike.coe_injective ((dense_reciprocity p z).equalizer hf hc
    (congrArg DFunLike.coe (hf'.trans he'.symm)))

omit [IsSeparated p] [TopologicalSpace T] [DiscreteTopology T] in
/-- In a discrete torsion quotient a positive multiple of any one closed
point belongs to the kernel and has strictly positive degree. -/
theorem character_degree_ne_bot (ht : IsAddTorsion T) (φ : Classes p →+ T) :
    φ.ker.map (degree p) ≠ ⊥ := by
  have := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨y, _, hy⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := X))
    isClosed_univ.isLocallyClosed
  let x : closedPoints X := ⟨y, hy⟩
  obtain ⟨n, hn, he⟩ :=
    (ht (φ (cycles p (ZeroCycle.point x)))).exists_nsmul_eq_zero
  rw [← map_nsmul] at he
  intro hbot
  have hm : degree p (n • cycles p (ZeroCycle.point x)) ∈ φ.ker.map (degree p) :=
    ⟨_, he, rfl⟩
  rw [hbot, AddSubgroup.mem_bot, map_nsmul, degree_cycles, ZeroCycle.degree_point,
    nsmul_eq_mul] at hm
  exact (mul_pos (Int.natCast_pos.mpr hn)
    (Int.natCast_pos.mpr (p.residueDegree_pos_of_closed x))).ne' hm

/-- The open subgroup assertion gives existence, including for infinite
discrete torsion targets. -/
theorem OpenCorrespondence.extension (h : OpenCorrespondence p z)
    (ht : IsAddTorsion T) (φ : Classes p →+ T) (hφ : Continuous φ) :
    ∃! ψ : A z →+ T, Continuous ψ ∧ ψ.comp (reciprocity p z) = φ := by
  have ho : IsOpen (φ.ker : Set (Classes p)) := (isOpen_discrete ({0} : Set T)).preimage hφ
  have := QuotientAddGroup.discreteTopology ho
  exact Corresponds.existsUnique_extension φ (h ⟨φ.ker, ho⟩ (character_degree_ne_bot ht φ))
    (dense_reciprocity p z)

/-- A geometric open subgroup correspondence supplies interpolation at all points. -/
theorem OpenCorrespondence.interpolates (h : OpenCorrespondence p z)
    (ht : IsAddTorsion T) (φ : Classes p →+ T) (hφ : Continuous φ) :
    Interpolates p φ (𝟙 X) := by
  obtain ⟨ψ, ⟨hc, he⟩, _⟩ := h.extension ht φ hφ
  have hh : Matches p φ (𝟙 X) ψ := by
    intro F _ _ x
    rw [Category.comp_id, ← reciprocity_fieldClass p z, ← AddMonoidHom.comp_apply, he]
  exact hh.interpolates hc

/-- Conversely, interpolation for all torsion targets detects every
open subgroup of nonzero degree. -/
theorem openCorrespondence_of_interpolation (p : X ⟶ Spec (.of k)) [Smooth p]
    [QuasiCompact p] [IsSeparated p] (z : Spec (.of Ω) ⟶ X)
    (h : ∀ {B : Type u} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B],
      IsAddTorsion B → ∀ f : Classes p →+ B, Continuous f → Interpolates p f (𝟙 X)) :
    OpenCorrespondence p z := by
  intro H hH
  have := QuotientAddGroup.discreteTopology H.isOpen
  have hi := h (quotient_torsion p H.toAddSubgroup H.isOpen hH) (QuotientAddGroup.mk' _)
    QuotientAddGroup.continuous_mk
  obtain ⟨ψ, ⟨hc, he⟩, _⟩ := hi.extension QuotientAddGroup.continuous_mk z
  exact corresponds_of_extension _ _ (dense_reciprocity p z) ψ hc he

end HigherDimensionalClassFieldTheory.Wiesend
