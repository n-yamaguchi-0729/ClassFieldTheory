/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniGeneratingSystem

/-! # An open set of parameters whose section does not vanish identically -/

public section

universe u v

open CategoryTheory AlgebraicGeometry

namespace Stacks.Bertini.FamilyDivisors

variable (D : FamilyDivisors.{u, v})

/-- The universal divisor of a generating linear system is a proper closed
subset of the space of pairs (point, parameter). This also holds over a finite field. -/
theorem exists_outside_universalDivisor (h : D.Generates) (x : D.X) :
    ∃ y : D.parameterSpace, y ∉ D.universalDivisor.support := by
  obtain ⟨v, hv⟩ : ∃ v, x ∉ D.divisorSet v := by
    by_contra! he
    have hm : x ∈ D.commonZeroSet := Set.mem_iInter.mpr he
    rw [D.commonZeroSet_eq_empty_of_generates h] at hm
    exact hm
  let c : Fin (Module.finrank D.k D.V) → D.k := fun i ↦ D.basis.repr v i
  have hc : ∑ i, c i • D.basis i = v := D.basis.sum_repr v
  let g : D.X ⟶ D.parameterSpace :=
    AffineSpace.homOfVector (𝟙 D.X) (fun i : D.basisIndex ↦ D.baseScalar (c i.down))
  have hs : D.sectionOf v = ∑ i, D.baseScalar (c i) • D.sectionOf (D.basis i) := by
    rw [← hc, sectionOf, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ D.sectionOf_smul _ _
  have hg : D.divisor v = D.universalDivisor.comap g := by
    rw [← Scheme.IdealSheafData.comap_id (D.divisor v), divisor,
      ← Divisors.zeroScheme_pullback, hs, map_sum]
    simp only [SectionsEqualizer.pullbackGlobalSections_smul, Scheme.Hom.id_appTop,
      CommRingCat.id_apply]
    exact zeroScheme_sum_smul_comap D.L D.parameterProjection g (𝟙 D.X)
      (AffineSpace.homOfVector_over _ _)
      (fun i ↦ AffineSpace.coord D.X (ULift.up i)) (fun i ↦ D.baseScalar (c i))
      (fun i ↦ AffineSpace.homOfVector_appTop_coord _ _ (ULift.up i))
      (fun i ↦ D.sectionOf (D.basis i))
  refine ⟨g x, fun hx ↦ hv ?_⟩
  rw [divisorSet, Scheme.IdealSheafData.mem_supportSet_iff_mem_support, hg,
    Scheme.IdealSheafData.support_comap]
  exact hx

/-- The projection of the complement of the universal divisor is open.
A point of that image gives a nonzero specialized section, since a witness
outside the zero locus lifts through the cartesian square of parameter spaces. -/
theorem exists_open_specializedSection_ne_zero
    (h : D.Generates) (x : D.X) :
    ∃ U : D.parameterBase.Opens, U.carrier.Nonempty ∧
      ∀ (K : Type u) [Field K] [Algebra D.k K] (a : Fin (Module.finrank D.k D.V) → K),
        (∀ p : Spec (.of K), D.parameterPoint a p ∈ U) → D.specializedSection K a ≠ 0 := by
  have : UniversallyOpen D.parameterBaseMap :=
    MorphismProperty.of_isPullback (P := @UniversallyOpen)
      (AffineSpace.isPullback_map D.toBase).flip
      (inferInstanceAs (UniversallyOpen D.toBase))
  let W : Set D.parameterSpace := (D.universalDivisor.support : Set D.parameterSpace)ᶜ
  have hw : IsOpen W := D.universalDivisor.support.isClosed.isOpen_compl
  let U : D.parameterBase.Opens :=
    ⟨D.parameterBaseMap '' W, D.parameterBaseMap.isOpenMap W hw⟩
  obtain ⟨y, hy⟩ := D.exists_outside_universalDivisor h x
  refine ⟨U, ⟨_, y, hy, rfl⟩, ?_⟩
  intro K _ _ a ha hzero
  let t : Spec (.of K) := IsLocalRing.closedPoint K
  obtain ⟨b, hb, he⟩ := ha t
  obtain ⟨c, hc, _⟩ := Scheme.exists_preimage_of_isPullback
    (D.isPullback_fibreParameterMap K a) b t he
  have hmiss : c ∉ (D.specializedDivisor K a).support := by
    rw [D.specializedDivisor_eq_comap, Scheme.IdealSheafData.support_comap]
    intro hmem
    apply hb
    rw [← hc]
    exact hmem
  let L := (Scheme.Modules.pullback (D.baseChangeToX K)).obj D.L
  refine Divisors.ne_zero_of_notMem_supportSet_comap L (D.specializedSection K a)
    (𝟙 (D.baseChange K)) (z := c) ?_ ?_
  · rw [Scheme.IdealSheafData.mem_supportSet_iff_mem_support]
    exact hmiss
  rw [hzero, map_zero]

end Stacks.Bertini.FamilyDivisors
