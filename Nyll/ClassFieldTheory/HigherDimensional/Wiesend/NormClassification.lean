/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.NormCriterion
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenCorrespondence
public import Nyll.ClassFieldTheory.HigherDimensional.PointedQuotient

/-! # Norm subgroups and the pointed deck quotient

The quotient is identified by its values on lifts of reciprocity elements.
The opposite group occurs because the fibre action is on the left.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale ProCGroups.Abelian EtaleFundamentalGroups
open scoped FintypeCatDiscrete

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] {p : X ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p]
    [IsSeparated p] (x : Spec (.of Ω) ⟶ X) (N : AddSubgroup (Classes p))

/-- An identification of the deck group with the specified class quotient,
induced by reciprocity at a point of the fibre over the base point. -/
def PointedQuotient (V : FiniteEtale X) [hV : IsGalois V] : Prop :=
  RealizesQuotient x (reciprocity p x) N V

local notation "ρ" => reciprocity p x

/-- Realize any subgroup in the open subgroup correspondence by a
pointed abelian Galois cover. -/
theorem exists_abelian_cover_of_corresponds (h : Corresponds ρ N) :
    ∃ (V : FiniteEtale X) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
      normSubgroup p V = N ∧ PointedQuotient x N V := by
  obtain ⟨V, hV, ha, hr, eq⟩ := exists_pointed_deck_quotient x ρ N
    (continuous_reciprocity p x) (dense_reciprocity p x) h
  have := connectedSpace_left_of_isConnected V
  let y := V.left.algClosedPointHom (Classical.arbitrary V.left)
  exact ⟨V, hV, ha, AddSubgroup.ext fun a =>
    (mem_normSubgroup_iff p x V y a).trans (hr y a).symm, eq⟩

variable (W : FiniteEtale X) [ConnectedSpace W.left]

theorem normSubgroup_corresponds : Corresponds ρ (normSubgroup p W) := by
  have := QuotientAddGroup.discreteTopology (isOpen_normSubgroup p W)
  obtain ⟨φ, _, he⟩ := exists_norm_character p x W
  exact corresponds_of_extension ρ _ (dense_reciprocity p x)
    φ.toMonoidHom.toAdditiveLeft φ.continuous (AddMonoidHom.ext he)

/-- Comparison with an abelian target for every connected cover. -/
theorem hom_iff_normSubgroup_le (V : FiniteEtale X) [IsGalois V] [IsMulCommutative (Aut V)] :
    Nonempty (W ⟶ V) ↔ normSubgroup p W ≤ normSubgroup p V := by
  have : ConnectedSpace V.left := connectedSpace_left_of_isConnected V
  let z := X.genericExtensionMorphism (AlgebraicClosure X.functionField)
  let y := (W.left.algClosedPoint (Classical.arbitrary W.left)).hom
  let v := (V.left.algClosedPoint (Classical.arbitrary V.left)).hom
  have : ConnectedSpace ((𝟭 Scheme).obj W.left) := inferInstanceAs (ConnectedSpace W.left)
  have : ConnectedSpace ((𝟭 Scheme).obj V.left) := inferInstanceAs (ConnectedSpace V.left)
  rw [hom_iff_abelian_range_le z W y V v, normSubgroup_preimage p z W y,
    normSubgroup_preimage p z V v]
  exact (openPreimage_le_iff (reciprocity p z) (dense_reciprocity p z)
    ⟨(abelianFundamentalGroupHom (Y := X) y W.hom z).toMonoidHom.range,
      isOpen_abelianFundamentalGroupHom_range z W.hom y⟩
    ⟨(abelianFundamentalGroupHom (Y := X) v V.hom z).toMonoidHom.range,
      isOpen_abelianFundamentalGroupHom_range z V.hom v⟩).symm

/-- A maximal abelian subcover of a connected finite étale cover,
including the reciprocity isomorphism for the original norm group. -/
theorem exists_maximal_abelian_norm_subcover :
    ∃ (V : FiniteEtale X) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
      Nonempty (W ⟶ V) ∧ normSubgroup p V = normSubgroup p W ∧
      (∀ (T : FiniteEtale X) [IsGalois T] [IsMulCommutative (Aut T)],
        Nonempty (W ⟶ T) ↔ Nonempty (V ⟶ T)) ∧ PointedQuotient x (normSubgroup p W) V := by
  obtain ⟨V, hV, hc, he, e⟩ := exists_abelian_cover_of_corresponds x (normSubgroup p W)
    (normSubgroup_corresponds x W)
  refine ⟨V, hV, hc, (hom_iff_normSubgroup_le W V).mpr he.ge, he, ?_, e⟩
  intro T _ _
  have := connectedSpace_left_of_isConnected V
  rw [hom_iff_normSubgroup_le (p := p) W T, hom_iff_normSubgroup_le (p := p) V T, he]

/-- An unconditional characterization of norms by the topology of
the fundamental group. -/
theorem norm_iff_corresponds :
    (∃ V : FiniteEtale X, ConnectedSpace V.left ∧ normSubgroup p V = N) ↔ Corresponds ρ N := by
  constructor
  · rintro ⟨V, _, rfl⟩
    exact normSubgroup_corresponds x V
  · intro h
    obtain ⟨V, _, _, he, _⟩ := exists_abelian_cover_of_corresponds x N h
    exact ⟨V, connectedSpace_left_of_isConnected V, he⟩

variable {x}

omit [QuasiCompact p] [IsSeparated p] in
theorem OpenCorrespondence.finite_quotient_iff (h : OpenCorrespondence p x)
    (ho : IsOpen (N : Set (Classes p))) :
    Finite (Classes p ⧸ N) ↔ N.map (degree p) ≠ ⊥ := by
  refine ⟨?_, fun hn ↦ (h ⟨N, ho⟩ hn).2⟩
  have hd : (degree p).range ≠ ⊥ := by
    obtain ⟨t, ht⟩ := exists_positive_cycle p
    intro he
    have hm : degree p (cycles p t) ∈ (degree p).range := ⟨_, rfl⟩
    rw [he, AddSubgroup.mem_bot, degree_cycles] at hm
    exact ht.ne' hm
  exact fun hf ↦ ((finite_quotient_iff_degree _ N hd).mp hf).2

/-- The norm classification follows already from the open subgroup
correspondence on the base. -/
theorem OpenCorrespondence.norm_iff (h : OpenCorrespondence p x) :
    (∃ V : FiniteEtale X, ConnectedSpace V.left ∧ normSubgroup p V = N) ↔
      IsOpen (N : Set (Classes p)) ∧ Finite (Classes p ⧸ N) := by
  constructor
  · rintro ⟨V, _, rfl⟩
    exact ⟨isOpen_normSubgroup p V, (normSubgroup_corresponds x V).2⟩
  · rintro ⟨ho, hf⟩
    exact (norm_iff_corresponds x N).mpr (h ⟨N, ho⟩ ((h.finite_quotient_iff N ho).mp hf))

namespace CoverSequences

variable (x) (h : CoverSequences p)

include h in
theorem exists_abelian_cover (ho : IsOpen (N : Set (Classes p))) [hf : Finite (Classes p ⧸ N)] :
    ∃ (V : FiniteEtale X) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
      normSubgroup p V = N ∧ PointedQuotient x N V :=
  exists_abelian_cover_of_corresponds x N ((h.base x).openCorrespondence p x ⟨N, ho⟩
    (((h.base x).finite_quotient_iff N ho).mp hf))

include h in
theorem norm_iff :
    (∃ V : FiniteEtale X, ConnectedSpace V.left ∧ normSubgroup p V = N) ↔
      IsOpen (N : Set (Classes p)) ∧ Finite (Classes p ⧸ N) := by
  let z := X.genericExtensionMorphism (AlgebraicClosure X.functionField)
  exact ((h.base z).openCorrespondence p z).norm_iff N

end CoverSequences

end HigherDimensionalClassFieldTheory.Wiesend
