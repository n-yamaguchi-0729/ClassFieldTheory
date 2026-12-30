/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.NormClassification
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianCriterion

/-! # The arithmetic existence theorem on the henselian ideles -/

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
    (N : AddSubgroup (HenselianClasses p))

include hX

/-- Every open subgroup has finite index and recovers a pointed
abelian Galois cover whose norm group is exactly the given subgroup. -/
theorem exists_henselian_abelian_cover (ho : IsOpen (N : Set (HenselianClasses p))) :
    ∃ (V : FiniteEtale X) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
      henselianNormSubgroup p V = N ∧ RealizesQuotient z (henselianReciprocity p z) N V := by
  have h := arithmeticSequence_of_dominant p hX z
  obtain ⟨V, hV, ha, hr, eq⟩ := exists_pointed_deck_quotient z (henselianReciprocity p z) N
    (continuous_henselianReciprocity p z) h.dense_henselianReciprocity
    (h.henselian_corresponds ⟨N, ho⟩)
  have := connectedSpace_left_of_isConnected V
  let y := V.left.algClosedPointHom (Classical.arbitrary V.left)
  exact ⟨V, hV, ha, AddSubgroup.ext fun a =>
    (mem_henselianNormSubgroup_iff p hX z V y a).trans (hr y a).symm, eq⟩

/-- The norm groups from connected covers are precisely the open subgroups.
One can always choose an abelian Galois cover. -/
theorem henselian_norm_iff :
    (∃ W : FiniteEtale X, ConnectedSpace W.left ∧ henselianNormSubgroup p W = N) ↔
      IsOpen (N : Set (HenselianClasses p)) := by
  constructor
  · rintro ⟨W, _, rfl⟩
    exact isOpen_henselianNormSubgroup p W
  · intro ho
    let x := X.algClosedPointHom (Classical.arbitrary X)
    obtain ⟨V, _, _, he, -⟩ := exists_henselian_abelian_cover p hX x N ho
    exact ⟨V, connectedSpace_left_of_isConnected V, he⟩

variable (W : FiniteEtale X) [ConnectedSpace W.left]

/-- Domination of an abelian cover is equivalent to inclusion of norms. -/
theorem hom_iff_henselianNormSubgroup_le (V : FiniteEtale X) [IsGalois V]
    [IsMulCommutative (Aut V)] :
    Nonempty (W ⟶ V) ↔ henselianNormSubgroup p W ≤ henselianNormSubgroup p V := by
  have := connectedSpace_left_of_isConnected V
  rw [henselianNormSubgroup_le_iff]
  exact hom_iff_normSubgroup_le p hX W V

/-- The maximal abelian subcover of an arbitrary connected finite
étale cover, with the deck quotient identified by reciprocity. -/
theorem exists_maximal_abelian_henselian_norm_subcover :
    ∃ (V : FiniteEtale X) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
      Nonempty (W ⟶ V) ∧ henselianNormSubgroup p V = henselianNormSubgroup p W ∧
      (∀ (T : FiniteEtale X) [IsGalois T] [IsMulCommutative (Aut T)],
        Nonempty (W ⟶ T) ↔ Nonempty (V ⟶ T)) ∧
      RealizesQuotient z (henselianReciprocity p z) (henselianNormSubgroup p W) V := by
  obtain ⟨V, hV, hc, he, e⟩ := exists_henselian_abelian_cover p hX z _
    (isOpen_henselianNormSubgroup p W)
  refine ⟨V, hV, hc, (hom_iff_henselianNormSubgroup_le p hX W V).mpr he.ge, he, ?_, e⟩
  intro T _ _
  have := connectedSpace_left_of_isConnected V
  rw [hom_iff_henselianNormSubgroup_le p hX W T, hom_iff_henselianNormSubgroup_le p hX V T, he]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
