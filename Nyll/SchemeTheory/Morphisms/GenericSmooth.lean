/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.RegularMultisection
public import Nyll.SchemeTheory.Morphisms.SmoothGenericOpen
public import Nyll.SchemeTheory.Morphisms.ArithmeticFlat
import StacksFrontier.AlgebraicGeometry.CoherentPushforwardCriteria.ClosureSubscheme

/-! # Generic smoothness and locally closed multisections in characteristic zero -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {S D : Scheme.{u}} [IsIntegral S]

/-- Smoothness at the generic point follows by testing the integral
generic fibre over a perfect field. -/
theorem Scheme.Hom.genericPoint_mem_smoothLocus_of_perfect_generic
    [IsLocallyNoetherian S] [IsIntegral D]
    (p : D ⟶ S) [LocallyOfFiniteType p] [IsDominant p]
    [PerfectField (S.residueField (genericPoint S))] :
    genericPoint D ∈ p.smoothLocus := by
  let η := genericPoint S
  let q := p.fiberToSpecResidueField η
  have : IsIntegral (p.fiber η) := isIntegral_fiber_genericPoint p
  have h : IsPullback (p.fiberι η) q p (S.fromSpecResidueField η) := .of_hasPullback _ _
  have hm : genericPoint (p.fiber η) ∈ q.smoothLocus :=
    q.genericPoint_mem_smoothLocus_of_perfectField (K := S.residueField η)
  rw [Scheme.Hom.smoothLocus_eq_preimage_of_isPullback h (Or.inr inferInstance)] at hm
  exact (genericPoint_specializes _).mem_open p.smoothLocus.isOpen hm

/-- A nonempty locally closed part of the generic fibre of a finite type
morphism has an integral affine étale multisection over a regular arithmetic
base. The point used to witness nonemptiness need not be closed. -/
theorem exists_arithmetic_multisection
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [IsDominant r]
    (hS : IsRegular S) (p : D ⟶ S) [LocallyOfFiniteType p]
    (Z : Set D) (hZ : IsClosed Z) (U : D.Opens)
    (hU : genericPoint S ∈ p '' (Z ∩ (U : Set D))) :
    ∃ (B : Scheme.{u}) (b : B ⟶ S) (s : B ⟶ D),
      IsIntegral B ∧ IsAffine B ∧ Etale b ∧ s ≫ p = b ∧ Set.range s ⊆ Z ∩ (U : Set D) := by
  obtain ⟨x, ⟨hx, hx'⟩, he⟩ := hU
  let I := Scheme.IdealSheafData.vanishingIdeal (Closeds.closure ({x} : Set D))
  let i := I.subschemeι
  have : IsIntegral I.subscheme :=
    Scheme.IdealSheafData.isIntegral_subscheme_vanishingIdeal_closure x
  let y : I.subscheme := ⟨x, subset_closure (Set.mem_singleton x)⟩
  have : IsDominant (i ≫ p) := by
    rw [isDominant_iff, DenseRange]
    apply Dense.mono _ (show Dense ({genericPoint S} : Set S) from
      dense_iff_closure_eq.mpr (isGenericPoint_def.mp (genericPoint_spec _)))
    exact Set.singleton_subset_iff.mpr ⟨y, he⟩
  have := r.arithmetic_locallyNoetherian
  have := r.arithmetic_generic_charZero
  let W := (i ⁻¹ᵁ U) ⊓ (i ≫ p).smoothLocus
  have hm : genericPoint I.subscheme ∈ W := ⟨(genericPoint_specializes y).mem_open
    (i ⁻¹ᵁ U).isOpen hx', (i ≫ p).genericPoint_mem_smoothLocus_of_perfect_generic⟩
  have : Nonempty W.toScheme := ⟨⟨_, hm⟩⟩
  have : Smooth (W.ι ≫ i ≫ p) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun t _ => t.property.2
  obtain ⟨B, b, s, _, _, _, hs⟩ := hS.exists_affine_multisection (W.ι ≫ i ≫ p)
  refine ⟨B, b, s ≫ W.ι ≫ i, inferInstance, inferInstance, inferInstance, by
    rw [Category.assoc, Category.assoc, hs], ?_⟩
  rintro _ ⟨a, rfl⟩
  exact ⟨closure_minimal (Set.singleton_subset_iff.mpr hx) hZ
    (W.ι (s a)).property, (s a).property.1⟩

end AlgebraicGeometry
