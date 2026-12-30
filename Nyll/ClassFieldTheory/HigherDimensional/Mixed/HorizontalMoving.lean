/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HorizontalModel
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.FieldPoint
public import Nyll.SchemeTheory.Morphisms.ArithmeticFlat
public import Nyll.ProCGroups.Abelian.CorrespondenceExtension
import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianGenericPoint

/-! # Discrete characters and moving on horizontal curves -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian Topology

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (z : Spec (.of Ω) ⟶ X)

local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "B" => Additive G
local notation "ρ" => reciprocity p z
local notation "D" => AddSubgroup.connectedComponentOfZero (Classes p)

/-- Kerz–Schmidt 8.1 for all flat integral normal arithmetic curves. -/
theorem arithmeticSequence_curve [IsNormal X] [Flat p] (hd : topologicalKrullDim X ≤ 1) :
    ArithmeticSequence p z := by
  have := p.arithmetic_dominant
  obtain ⟨K, _, _, j, _⟩ := p.exists_horizontal_open hd p.arithmetic_generic_nonclosed
  exact arithmeticSequence_horizontal K j p z

variable {p z}
variable {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (φ : Classes p →+ T) (hφ : Continuous φ)

include hφ

theorem ArithmeticSequence.extension (h : ArithmeticSequence p z) :
    ∃! ψ : B →+ T, Continuous ψ ∧ ψ.comp ρ = φ := by
  have h₀ : IsOpen (φ.ker : Set (Classes p)) := (isOpen_discrete {0}).preimage hφ
  have := QuotientAddGroup.discreteTopology h₀
  exact (h.corresponds ⟨φ.ker, h₀⟩).existsUnique_extension φ h.surjective.denseRange

theorem ArithmeticSequence.finite_range (h : ArithmeticSequence p z) :
    (Set.range φ).Finite := by
  obtain ⟨ψ, ⟨hc, he⟩, -⟩ := h.extension φ hφ
  have : CompactSpace B := inferInstanceAs (CompactSpace G)
  rw [← he]
  apply (isCompact_range hc).finite_of_discrete.subset
  rintro _ ⟨a, rfl⟩
  exact ⟨ρ a, rfl⟩

variable (p)

/-- On a number ring open every discrete value is obtained from an
arbitrarily small nonempty open, with no change in the value. -/
theorem horizontal_range (K : Type u) [Field K] [NumberField K]
    (j : X ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (V : X.Opens) [QuasiCompact V.ι] (hv : (V : Set X).Nonempty) :
    (φ.comp (mapClasses (V.ι ≫ p) p V.ι)).range = φ.range := by
  have := IsNormalIntegral.of_isOpenImmersion j
  have := p.arithmetic_noetherian
  have : Nonempty V.toScheme := hv.to_subtype
  have : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  let y := V.toScheme.genericExtensionMorphism (SeparableClosure V.toScheme.functionField)
  let w := y ≫ V.ι
  have h := arithmeticSequence_horizontal K j p w
  have h' := arithmeticSequence_horizontal K (V.ι ≫ j) (V.ι ≫ p) y
  obtain ⟨ψ, ⟨_, he⟩, -⟩ := h.extension φ hφ
  refine le_antisymm ?_ ?_
  · rintro _ ⟨a, rfl⟩
    exact ⟨mapClasses (V.ι ≫ p) p V.ι a, rfl⟩
  rintro _ ⟨a, rfl⟩
  have := Scheme.Hom.isDominant_of_isOpenImmersion V.ι
  obtain ⟨b, hb⟩ := abelianFundamentalGroupHom_surjective_of_preimmersion y w V.ι
    (reciprocity p w a).toMul
  obtain ⟨c, hc⟩ := h'.surjective (Additive.ofMul b)
  have hh := reciprocity_mapClasses (V.ι ≫ p) p V.ι y w c
  rw [hc] at hh
  have heq := hb.symm.trans hh
  exact ⟨c, by
    rw [AddMonoidHom.comp_apply, ← he, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply]
    exact congrArg ψ (Additive.toMul.injective heq.symm)⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
