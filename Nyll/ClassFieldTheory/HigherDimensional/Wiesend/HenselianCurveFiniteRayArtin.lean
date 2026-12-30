/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveFiniteRayDegree
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.HenselianCurveRayGeometric
import Nyll.ProCGroups.Abelian.OpenDenseComparison
import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # The abelian étale fundamental group as the double ray limit

Use the character extension theorem at each finite stage. The
openness of a subgroup controls the boundary level. Its finite index
controls an independent period for the degree. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicCurve Topology
open EtaleFundamentalGroups.Inertia FunctionField.RayClass
open ProCGroups.InverseSystems AlgebraicGeometry.FiniteEtale ClassFormation

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral curveRayAddCommGroup
  discreteTopology_curveRayClasses instAddCommGroupAddInverseLimit

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (c : X ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]

local notation "u₀" => curveDegreeGenerator c
local notation "D" => curveRayModulus c
local notation "hD" => curveRayModulus_interior c

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)

local notation "Π" => Additive (TopologicalAbelianization π₁ᵉᵗ(z))
local notation "S" => curveFiniteRaySystem c

theorem exists_curveFiniteRayArtin (i : CurveRayIndex) :
    ∃! q : Π →+ (S).X i, Continuous q ∧
      q.comp (curveArtin c z) = (curveFiniteRayMap c i).toAddMonoidHom :=
  existsUnique_curveCharacter c z isAddTorsion_of_finite
    (curveFiniteRayMap c i).toAddMonoidHom (curveFiniteRayMap c i).continuous

/-- The continuous quotient of the fundamental group determined by
class field theory and the two congruences. -/
def curveFiniteRayArtin (i : CurveRayIndex) : Π →ₜ+ (S).X i where
  toAddMonoidHom := (exists_curveFiniteRayArtin c z i).exists.choose
  continuous_toFun := (exists_curveFiniteRayArtin c z i).exists.choose_spec.1

theorem curveFiniteRayArtin_apply (i : CurveRayIndex) (a : CurveClasses c) :
    curveFiniteRayArtin c z i (curveArtin c z a) = curveFiniteRayMap c i a :=
  DFunLike.congr_fun (exists_curveFiniteRayArtin c z i).exists.choose_spec.2 a

theorem surjective_curveFiniteRayArtin (i : CurveRayIndex) :
    Function.Surjective (curveFiniteRayArtin c z i) := by
  intro b
  obtain ⟨a, rfl⟩ := surjective_curveFiniteRayMap c i b
  exact ⟨curveArtin c z a, curveFiniteRayArtin_apply c z i a⟩

theorem compatible_curveFiniteRayArtin :
    (S).CompatibleMaps (fun i => curveFiniteRayArtin c z i) := by
  intro i j hij
  apply (dense_curveArtin c z).equalizer
    (((S).continuous_map hij).comp (curveFiniteRayArtin c z j).continuous)
    (curveFiniteRayArtin c z i).continuous
  funext a
  change (S).map hij (curveFiniteRayArtin c z j (curveArtin c z a)) =
    curveFiniteRayArtin c z i (curveArtin c z a)
  rw [curveFiniteRayArtin_apply, curveFiniteRayArtin_apply]
  exact congrFun (compatible_curveFiniteRayMap c i j hij) a

/-- Every finite-index open subgroup contains one of the two-variable
relations. No finite generation condition is imposed. -/
theorem exists_curveFiniteRayRelations_le (H : AddSubgroup (CurveClasses c))
    (ho : IsOpen (H : Set (CurveClasses c))) [Finite (CurveClasses c ⧸ H)] :
    ∃ i : CurveRayIndex, curveFiniteRayRelations c i ≤ H := by
  obtain ⟨n, _, hn⟩ := (hasBasis_curveRayUnits_nsmul c).mem_iff.mp
    (ho.mem_nhds H.zero_mem)
  obtain ⟨m, hm, he⟩ :=
    (isOfFinAddOrder_of_finite (QuotientAddGroup.mk' H u₀)).exists_nsmul_eq_zero
  rw [← map_nsmul] at he
  exact ⟨⟨n, m, hm⟩, sup_le hn (AddSubgroup.zmultiples_le.mpr
    ((QuotientAddGroup.eq_zero_iff _).mp he))⟩

/-- Every open subgroup on the Galois side contains the kernel of a
finite arithmetic ray quotient. -/
theorem exists_curveFiniteRayArtin_ker_le (U : OpenAddSubgroup Π) :
    ∃ i, (curveFiniteRayArtin c z i).toAddMonoidHom.ker ≤ U.toAddSubgroup := by
  let H := OpenAddSubgroup.comap (curveArtin c z) (continuous_curveArtin c z) U
  have := QuotientAddGroup.discreteTopology U.isOpen
  have : CompactSpace Π := (inferInstance : CompactSpace (TopologicalAbelianization π₁ᵉᵗ(z)))
  have : Finite (Π ⧸ U.toAddSubgroup) := finite_of_compact_of_discrete
  have : Finite (CurveClasses c ⧸ H.toAddSubgroup) := by
    let q := (QuotientAddGroup.mk' U.toAddSubgroup).comp (curveArtin c z)
    have he : H.toAddSubgroup = q.ker := by
      ext a
      exact (QuotientAddGroup.eq_zero_iff (N := U.toAddSubgroup) (curveArtin c z a)).symm
    rw [he]
    exact Finite.of_injective (QuotientAddGroup.quotientKerEquivRange q)
      (QuotientAddGroup.quotientKerEquivRange q).injective
  obtain ⟨i, hi⟩ := exists_curveFiniteRayRelations_le c H.toAddSubgroup H.isOpen
  let V : OpenAddSubgroup Π :=
    ⟨(curveFiniteRayArtin c z i).toAddMonoidHom.ker,
      (isOpen_discrete ({0} : Set ((S).X i))).preimage (curveFiniteRayArtin c z i).continuous⟩
  refine ⟨i, (ProCGroups.Abelian.comap_le_iff_of_dense (curveArtin c z)
    (continuous_curveArtin c z) (dense_curveArtin c z) V U).mp ?_⟩
  intro a ha
  change curveFiniteRayArtin c z i (curveArtin c z a) = 0 at ha
  rw [curveFiniteRayArtin_apply, curveFiniteRayMap_eq_zero] at ha
  exact hi ha

theorem curveFiniteRayArtin_separates (g : Π)
    (hg : ∀ i, curveFiniteRayArtin c z i g = 0) : g = 0 := by
  have : CompactSpace Π := (inferInstance : CompactSpace (TopologicalAbelianization π₁ᵉᵗ(z)))
  have : T2Space Π := (inferInstance : T2Space (TopologicalAbelianization π₁ᵉᵗ(z)))
  have : TotallyDisconnectedSpace Π :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)
  have := ProCGroups.Abelian.nonarchimedean_of_totallyDisconnected Π
  by_contra h
  obtain ⟨U, hu⟩ := NonarchimedeanAddGroup.is_nonarchimedean ({g} : Set Π)ᶜ
    (isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm h))
  obtain ⟨i, hi⟩ := exists_curveFiniteRayArtin_ker_le c z U
  exact hu (hi (hg i)) rfl

/-- Continuous class field theory on all finite ray levels with degree
taken independently modulo every positive integer. -/
def curveArithmeticRayEquiv : Π ≃ₜ+ (S).inverseLimit := by
  have : CompactSpace Π := (inferInstance : CompactSpace (TopologicalAbelianization π₁ᵉᵗ(z)))
  exact (S).addEquivOfSeparating (curveFiniteRayArtin c z)
    (compatible_curveFiniteRayArtin c z) (surjective_curveFiniteRayArtin c z)
    (curveFiniteRayArtin_separates c z)

theorem curveArithmeticRayEquiv_projection (i : CurveRayIndex) (g : Π) :
    (S).projection i (curveArithmeticRayEquiv c z g) = curveFiniteRayArtin c z i g := rfl

theorem curveArithmeticRayEquiv_artin (i : CurveRayIndex) (a : CurveClasses c) :
    (S).projection i (curveArithmeticRayEquiv c z (curveArtin c z a)) = curveFiniteRayMap c i a :=
  curveFiniteRayArtin_apply c z i a

theorem curveArithmeticRayEquiv_split (i : CurveRayIndex) (a : CurveClasses c) :
    curveFiniteRaySplit c i ((S).projection i (curveArithmeticRayEquiv c z (curveArtin c z a))) =
      (curveRayZeroProjection c i.level (curveDegreeZeroPart c a),
        (curveDegreeCoordinate c a : ZMod i.modulus)) := by
  rw [curveArithmeticRayEquiv_artin, curveFiniteRaySplit_map]

end HigherDimensionalClassFieldTheory.Wiesend
