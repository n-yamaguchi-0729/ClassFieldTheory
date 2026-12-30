/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.NormCriterion
public import Nyll.ClassFieldTheory.HigherDimensional.PointedQuotient
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianDomination

/-! # Kerz–Schmidt, Theorem 8.1, the arithmetic norm correspondence -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale ProCGroups.Abelian
open scoped FintypeCatDiscrete

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] [IsDominant p]
    (hX : IsRegular X) (z : Spec (.of Ω) ⟶ X)
    (N : AddSubgroup (Classes p))

include hX

/-- Every open subgroup has finite index and recovers a pointed
abelian Galois cover whose norm group is exactly the given subgroup. -/
theorem exists_abelian_cover (ho : IsOpen (N : Set (Classes p))) :
    ∃ (V : FiniteEtale X) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
      normSubgroup p V = N ∧ RealizesQuotient z (reciprocity p z) N V := by
  have h := arithmeticSequence_of_dominant p hX z
  obtain ⟨V, hV, ha, hr, eq⟩ := exists_pointed_deck_quotient z (reciprocity p z) N
    (continuous_reciprocity p z) h.surjective.denseRange (h.corresponds ⟨N, ho⟩)
  have := connectedSpace_left_of_isConnected V
  let y := V.left.algClosedPointHom (Classical.arbitrary V.left)
  exact ⟨V, hV, ha, AddSubgroup.ext fun a =>
    (mem_normSubgroup_iff p hX z V y a).trans (hr y a).symm, eq⟩

theorem finite_quotient_of_isOpen (ho : IsOpen (N : Set (Classes p))) :
    Finite (Classes p ⧸ N) := by
  let x := X.algClosedPointHom (Classical.arbitrary X)
  exact ((arithmeticSequence_of_dominant p hX x).corresponds ⟨N, ho⟩).2

/-- The norm groups from connected covers are precisely the open subgroups.
One can always choose an abelian Galois cover. -/
theorem norm_iff :
    (∃ W : FiniteEtale X, ConnectedSpace W.left ∧ normSubgroup p W = N) ↔
      IsOpen (N : Set (Classes p)) := by
  constructor
  · rintro ⟨W, _, rfl⟩
    exact isOpen_normSubgroup p W
  · intro ho
    let x := X.algClosedPointHom (Classical.arbitrary X)
    obtain ⟨V, _, _, he, -⟩ := exists_abelian_cover p hX x N ho
    exact ⟨V, connectedSpace_left_of_isConnected V, he⟩

variable (W : FiniteEtale X) [ConnectedSpace W.left]

/-- Domination of an abelian cover is equivalent to inclusion of norms. -/
theorem hom_iff_normSubgroup_le (V : FiniteEtale X) [IsGalois V] [IsMulCommutative (Aut V)] :
    Nonempty (W ⟶ V) ↔ normSubgroup p W ≤ normSubgroup p V := by
  have := connectedSpace_left_of_isConnected V
  let x := X.algClosedPointHom (Classical.arbitrary X)
  let y := W.left.algClosedPointHom (Classical.arbitrary W.left)
  let v := V.left.algClosedPointHom (Classical.arbitrary V.left)
  rw [hom_iff_abelian_range_le x W y V v]
  constructor
  · intro h a ha
    exact (mem_normSubgroup_iff p hX x V v a).mpr
      (h ((mem_normSubgroup_iff p hX x W y a).mp ha))
  · intro h g hg
    obtain ⟨a, ha⟩ := (arithmeticSequence_of_dominant p hX x).surjective (Additive.ofMul g)
    have he : (reciprocity p x a).toMul = g := congrArg Additive.toMul ha
    rw [← he] at hg ⊢
    exact (mem_normSubgroup_iff p hX x V v a).mp
      (h ((mem_normSubgroup_iff p hX x W y a).mpr hg))

/-- The maximal abelian subcover of an arbitrary connected finite
étale cover, with the deck quotient identified by reciprocity. -/
theorem exists_maximal_abelian_norm_subcover :
    ∃ (V : FiniteEtale X) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
      Nonempty (W ⟶ V) ∧ normSubgroup p V = normSubgroup p W ∧
      (∀ (T : FiniteEtale X) [IsGalois T] [IsMulCommutative (Aut T)],
        Nonempty (W ⟶ T) ↔ Nonempty (V ⟶ T)) ∧
      RealizesQuotient z (reciprocity p z) (normSubgroup p W) V := by
  obtain ⟨V, hV, hc, he, e⟩ := exists_abelian_cover p hX z _ (isOpen_normSubgroup p W)
  refine ⟨V, hV, hc, (hom_iff_normSubgroup_le p hX W V).mpr he.ge, he, ?_, e⟩
  intro T _ _
  have := connectedSpace_left_of_isConnected V
  rw [hom_iff_normSubgroup_le p hX W T, hom_iff_normSubgroup_le p hX V T, he]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
