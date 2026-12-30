/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.BoundaryClasses
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.NormPrime

/-! # Norms on ordinary ideal classes from the full idèle norm -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]
variable (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]

open IdeleGroup

/-- If every prime above an interior prime is interior, the full idèle norm
also descends after forgetting the boundary. -/
theorem classNorm_mem_boundaryClasses
    (U : Set (HeightOneSpectrum (𝓞 K))) (V : Set (HeightOneSpectrum (𝓞 L)))
    (h : ∀ w ∈ V, finitePlaceBelow (K := K) w ∈ U)
    (hh : ∀ w, finitePlaceBelow (K := K) w ∈ U → w ∈ V)
    (a : Classes L V) (ha : a ∈ boundaryClasses L V) :
    classNorm K L U V h a ∈ boundaryClasses K U := by
  obtain ⟨b, hb, rfl⟩ := ha
  change divisor L V (finiteCoordinates b) = 1 at hb
  have hu := (divisor_eq_one_iff L V _).mp hb
  change classNorm K L U V h (fromIdele L V b) ∈ _
  rw [classNorm_fromIdele]
  refine ⟨_, ?_, rfl⟩
  change divisor K U (finiteCoordinates (IdeleGroup.norm K L b)) = 1
  apply (divisor_eq_one_iff K U _).mpr
  intro v hv
  apply (FiniteIdeleGroup.localOrder_eq_zero_iff v
    (finiteComponent v (IdeleGroup.norm K L b))).mp
  rw [finiteComponentOrder_norm]
  apply Finset.sum_eq_zero
  intro w _
  have hw := (FiniteIdeleGroup.localOrder_eq_zero_iff w.val (finiteComponent w.val b)).mpr
    (hu w.val (hh w.val (w.property.symm ▸ hv)))
  rw [hw, mul_zero]

local notation "N" => classNorm K L Set.univ Set.univ
    (fun w _ => Set.mem_univ (finitePlaceBelow (K := K) w))

/-- The norm on ordinary ideal classes. -/
def ordinaryNorm : ClassGroup (𝓞 L) →* ClassGroup (𝓞 K) :=
  (toOrdinary L).liftOfSurjective (surjective_toOrdinary L)
    ⟨(toOrdinary K).comp (N).toMonoidHom, by
      intro a ha
      change N a ∈ (toOrdinary K).ker
      rw [toOrdinary_ker, ← boundaryClasses_univ] at ha ⊢
      exact classNorm_mem_boundaryClasses K L _ _ _ (fun _ _ => trivial) a ha⟩

theorem ordinaryNorm_toOrdinary (a : Classes L Set.univ) :
    ordinaryNorm K L (toOrdinary L a) = toOrdinary K (N a) :=
  (toOrdinary L).liftOfRightInverse_comp_apply _ _ _ a

@[simp]
theorem ordinaryNorm_idealClass (a : IdeleGroup L) :
    ordinaryNorm K L (idealClass a) = idealClass (IdeleGroup.norm K L a) := by
  rw [← toOrdinary_fromIdele, ordinaryNorm_toOrdinary, classNorm_fromIdele,
    toOrdinary_fromIdele]

/-- On prime ideals this is the prime below raised to the residue degree. -/
theorem ordinaryNorm_prime (w : HeightOneSpectrum (𝓞 L)) :
    ordinaryNorm K L (ClassGroup.mk L (ClassFieldTheory.finitePrimeFractionalIdeal w)) =
      ClassGroup.mk K (ClassFieldTheory.finitePrimeFractionalIdeal
        (finitePlaceBelow (K := K) w)) ^ w.asIdeal.inertiaDeg (𝓞 K) := by
  rw [← idealClass_finitePrimeIdele, ← toOrdinary_fromIdele, ordinaryNorm_toOrdinary,
    classNorm_prime _ _ _ _ _ _ trivial, map_pow, toOrdinary_fromIdele,
    idealClass_finitePrimeIdele]

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
