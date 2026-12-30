/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ComponentSequence
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.GeometricCases
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Pushforward
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianGeometricHom
import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # Exactness and compactness from one curve with open abelian image -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ClassFormation

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] IsVariety.toIsIntegral

variable {k Ω L : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    [Field L] [IsSepClosed L] {X Y : Scheme.{u}} [IsIntegral X]
    {p : X ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [IsSeparated p]
    {z : Spec (.of Ω) ⟶ X} (h : OpenCorrespondence p z)
    (q : Y ⟶ Spec (.of k)) (w : Spec (.of L) ⟶ Y)
    (i : Y ⟶ X) [IsFinite i] (hi : i ≫ p = q)
    (ho : IsOpen (Set.range (abelianFundamentalGroupHom w i z)))

local notation "B" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "δ" =>
  MonoidHom.toAdditiveLeft (ContinuousMonoidHom.toMonoidHom (profiniteDegree p z))

include hi ho

/-- An open image on fundamental groups gives an open subgroup in the
image on degree-zero parts. Only the image assertion is used upstairs. -/
theorem open_reciprocityZero_of_finite [IsIntegral Y] [LocallyOfFiniteType q]
    (he : Function.Exact (reciprocity q w) (degreeObstruction q w)) :
    ∃ V : OpenAddSubgroup (δ).ker, V.toAddSubgroup ≤ (reciprocityZero p z).range := by
  let u := abelianFundamentalGroupHom w i z
  let V : OpenAddSubgroup (Additive B) := ⟨u.toMonoidHom.toAdditive.range, ho⟩
  refine ⟨OpenAddSubgroup.comap (δ).ker.subtype continuous_subtypeVal V, ?_⟩
  intro x hx
  obtain ⟨g, hg⟩ : ∃ g, abelianFundamentalGroupHom w i z g = x.val.toMul := hx
  have hx0 : (profiniteDegree p z x.val.toMul).toAdd = ((0 : ℤ) : ZHat) := by
    rw [Int.cast_zero]
    exact x.property
  rw [profiniteDegree_eq_intCast, ← hg, abelianArithmetic_map q w p z i hi,
    ← profiniteDegree_eq_intCast] at hx0
  have hm : degreeObstruction q w (Additive.ofMul g) = 0 :=
    (degreeModInt_eq_zero_iff _).mpr ⟨0, hx0.symm⟩
  obtain ⟨a, ha⟩ := (he _).mp hm
  have hd : degree q a = 0 := by
    apply zHat_intCast_injective
    rw [← profiniteDegree_reciprocity q w, ha]
    exact hx0
  have ht : push q p i hi a ∈ (degree p).ker := (degree_push q p i hi a).trans hd
  refine ⟨⟨_, ht⟩, Subtype.ext (Additive.toMul.injective ?_)⟩
  change (reciprocity p z (push q p i hi a)).toMul = x.val.toMul
  rw [← reciprocity_push q p i hi w z, ha]
  exact hg

/-- An open abelian image already yields exactness at the fundamental group
without a hypothesis on open subgroups of the class group. -/
theorem exact_of_finite [IsIntegral Y] [LocallyOfFiniteType q]
    (he : Function.Exact (reciprocity q w) (degreeObstruction q w)) :
    Function.Surjective (reciprocityZero p z) ∧
      Function.Exact (reciprocity p z) (degreeObstruction p z) := by
  obtain ⟨V, hv⟩ := open_reciprocityZero_of_finite q w i hi ho he
  have : TotallyDisconnectedSpace B :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)
  have hs : Function.Surjective (reciprocityZero p z) := by
    let U : OpenAddSubgroup (δ).ker := ⟨_, AddSubgroup.isOpen_mono hv V.isOpen⟩
    intro a
    have ha := dense_reciprocityZero p z a
    change a ∈ closure (U : Set _) at ha
    rwa [U.isClosed.closure_eq] at ha
  obtain ⟨a, ha⟩ := exists_positive_cycle p
  exact ⟨hs, exact_of_surjective_degree_zero (degree p) (reciprocity p z) (profiniteDegree p z)
    (profiniteDegree_reciprocity p z) (dense_reciprocity p z)
    (t := cycles p a) (by rwa [degree_cycles]) hs⟩

include h

theorem OpenCorrespondence.of_finite [IsIntegral Y] [LocallyOfFiniteType q]
    (he : Function.Exact (reciprocity q w) (degreeObstruction q w)) :
    ComponentSequence p z := by
  obtain ⟨V, hv⟩ := open_reciprocityZero_of_finite q w i hi ho he
  exact h.of_open_image V hv

/-- Kerz–Schmidt 8.11 and the remaining exactness assertions of 8.2
from the open subgroup correspondence and the open-image curve of 2.9. -/
theorem OpenCorrespondence.of_curve [IsCurve k q] [SmoothOfRelativeDimension 1 q] :
    ComponentSequence p z :=
  h.of_finite q w i hi ho (curve_geometricSequence q w).exact

end HigherDimensionalClassFieldTheory.Wiesend
