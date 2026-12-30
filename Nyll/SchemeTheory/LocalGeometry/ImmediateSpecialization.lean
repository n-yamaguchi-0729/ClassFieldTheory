/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.RegularCurveQuotient
public import StacksFrontier.AlgebraicGeometry.Properties.Dimension
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import StacksFrontier.Topology.Dimension.DimensionFunctionCatenary
import Mathlib.AlgebraicGeometry.FunctionField

/-! # Immediate specializations cut out by a regular curve in a local scheme -/

public section

universe u

open CategoryTheory TopologicalSpace IsLocalRing

namespace AlgebraicGeometry

variable {X : Scheme.{u}} {x : X}
    {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]

private theorem dvr_closedPoint
    (j : Spec (.of A) ⟶ Spec (X.presheaf.stalk x)) [IsClosedImmersion j] :
    (j ≫ X.fromSpecStalk x) (closedPoint A) = x := by
  have hc := j.isClosedEmbedding.isClosedMap {closedPoint A} (isClosed_singleton_closedPoint A)
  obtain ⟨b, hb, he⟩ := (specializes_closedPoint (j (closedPoint A))).mem_closed hc
    (Set.mem_image_of_mem j (Set.mem_singleton (closedPoint A)))
  change b = closedPoint A at hb
  subst b
  change X.fromSpecStalk x (j (closedPoint A)) = x
  rw [he, Scheme.fromSpecStalk_closedPoint]

/-- A closed immersion of a DVR spectrum into the local scheme cuts
out a saturated specialization on the original scheme. -/
theorem immediateSpecialization_of_dvr_immersion
    (j : Spec (.of A) ⟶ Spec (X.presheaf.stalk x)) [IsClosedImmersion j] :
    IsImmediateSpecialization ((j ≫ X.fromSpecStalk x) (genericPoint _)) x := by
  let a := genericPoint (Spec (.of A))
  let b := closedPoint A
  let i := X.fromSpecStalk x
  have hi : (j ≫ i) b = x := dvr_closedPoint j
  have ha : a.asIdeal = ⊥ := by
    unfold a
    rw [genericPoint_eq_bot_of_affine]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · exact ((genericPoint_specializes b).map (j ≫ i).continuous).trans (specializes_of_eq hi)
  · intro h
    have hab : a = b := (j ≫ i).isEmbedding.injective (h.trans hi.symm)
    exact IsDiscreteValuationRing.not_isField A
      (isField_iff_maximalIdeal_eq.mpr ((congrArg PrimeSpectrum.asIdeal hab.symm).trans ha))
  intro z hz hx
  obtain ⟨t, rfl⟩ : z ∈ Set.range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact hx
  have ht : j a ⤳ t := i.isEmbedding.isInducing.specializes_iff.mp hz
  obtain ⟨u, rfl⟩ := ht.mem_closed j.isClosedEmbedding.isClosed_range (Set.mem_range_self _)
  by_cases h : u.asIdeal = ⊥
  · exact Or.inl (congrArg (⇑(j ≫ i)) (PrimeSpectrum.ext (h.trans ha.symm)))
  have hm := Ring.DimensionLEOne.maximalOfPrime h u.isPrime
  have he : u = b := PrimeSpectrum.ext (eq_maximalIdeal hm)
  exact Or.inr ((congrArg (⇑(j ≫ i)) he).trans hi)


/-- Through a regular non-generic point one can cut a local curve
whose generic point belongs to any prescribed nonempty open. -/
theorem exists_dvr_specialization [IsIntegral X] (hx : x ≠ genericPoint X)
    (hr : IsRegularLocalRing (X.presheaf.stalk x)) (U : X.Opens) (hu : genericPoint X ∈ U) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : IsDiscreteValuationRing A)
      (i : Spec (.of A) ⟶ X), IsPreimmersion i ∧ i (closedPoint A) = x ∧
      i (genericPoint _) ∈ U ∧ IsImmediateSpecialization (i (genericPoint _)) x := by
  have hd : 0 < ringKrullDim (X.presheaf.stalk x) := by
    apply lt_of_le_of_ne ringKrullDim_nonneg_of_nontrivial
    intro he
    have h := (ringKrullDim_stalk_eq_zero_iff_mem_genericPoints X x).mp he.symm
    rw [genericPoints_eq_singleton] at h
    exact hx h
  obtain ⟨z, hz⟩ : genericPoint X ∈ Set.range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]
    exact genericPoint_specializes _
  let V : Set (PrimeSpectrum (X.presheaf.stalk x)) := X.fromSpecStalk x ⁻¹' (U : Set X)
  have hv : IsOpen V := U.isOpen.preimage (X.fromSpecStalk x).continuous
  have hz' : z ∈ V := show X.fromSpecStalk x z ∈ U from hz.symm ▸ hu
  obtain ⟨_, ⟨s, rfl⟩, hs, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hv z hz'
  have hs0 : s ≠ 0 := fun h ↦ (PrimeSpectrum.mem_basicOpen _ _).mp hs
    (h ▸ Ideal.zero_mem _)
  obtain ⟨B, _, _, _, f, hf, hfs⟩ := IsRegularLocalRing.exists_dvr_quotient hd s hs0
  let j : Spec (.of B) ⟶ Spec (X.presheaf.stalk x) := Spec.map (CommRingCat.ofHom f)
  have : IsClosedImmersion j := IsClosedImmersion.spec_of_surjective _ hf
  refine ⟨B, inferInstance, inferInstance, inferInstance, j ≫ X.fromSpecStalk x, inferInstance,
    ?_, ?_, immediateSpecialization_of_dvr_immersion j⟩
  · exact dvr_closedPoint j
  · apply hsub (a := j (genericPoint _))
    apply (PrimeSpectrum.mem_basicOpen _ _).mpr
    change f s ∉ (genericPoint (Spec (.of B))).asIdeal
    rw [genericPoint_eq_bot_of_affine]
    exact hfs

end AlgebraicGeometry
