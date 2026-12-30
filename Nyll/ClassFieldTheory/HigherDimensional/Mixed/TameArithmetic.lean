/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.RelativeClassification

/-! # Kerz–Schmidt 8.3 and 8.12 over the integers -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open CategoryTheory.PreGaloisCategory AlgebraicGeometry.FiniteEtale ProCGroups.Abelian

variable {X R : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (g : X ⟶ R)

local notation "A" => RelativeClasses p g
local notation "q" => relativeQuotient p g

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)

section Relative

variable [IsIntegral X]

/-- The relative form of arithmetic class field theory. The maximal
abelian subcover and the deck isomorphism are both part of the statement. -/
structure RelativeClassFieldTheory : Prop where
  /-- The base is an open arithmetic curve. -/
  model : HasNumberModel R
  /-- Topological exactness. -/
  sequence : RelativeSequence p g z
  /-- Norms and deck groups for arbitrary connected tame covers. -/
  quotient : ∀ W : FiniteEtale X, ConnectedSpace W.left → TameCover p g W →
    ∃ (V : FiniteEtale X) (_ : IsGalois V) (_ : IsMulCommutative (Aut V)),
      TameCover p g V ∧ Nonempty (W ⟶ V) ∧ relativeNorm p g model V = relativeNorm p g model W ∧
      (∀ (T : FiniteEtale X) [IsGalois T] [IsMulCommutative (Aut T)],
        Nonempty (W ⟶ T) ↔ Nonempty (V ⟶ T)) ∧
      RelativePointedQuotient p g z (relativeNorm p g model W) V
  /-- Existence and openness. -/
  norm : ∀ N : AddSubgroup A, (∃ W : FiniteEtale X, ConnectedSpace W.left ∧ TameCover p g W ∧
    relativeNorm p g model W = N) ↔ IsOpen (N : Set A)
  /-- Finite index is automatic. -/
  finite : ∀ N : AddSubgroup A, IsOpen (N : Set A) → Finite (A ⧸ N)

/-- Open subgroups on the two sides correspond by inverse image. -/
theorem RelativeSequence.corresponds (hs : RelativeSequence p g z)
    (U : OpenAddSubgroup A) : Corresponds (relativeReciprocity p g z) U.toAddSubgroup := by
  have : CompactSpace (Additive (TopologicalAbelianization π₁ᵉᵗ(z))) :=
    inferInstanceAs (CompactSpace (TopologicalAbelianization π₁ᵉᵗ(z)))
  apply corresponds_of_dense _ _ hs.surjective.denseRange
  refine ⟨⟨U.toAddSubgroup.map _, hs.isOpenMap _ U.isOpen⟩, ?_⟩
  let r := relativeReciprocity p g z
  change (U.toAddSubgroup.map r).comap r = U.toAddSubgroup
  rw [AddSubgroup.comap_map_eq, hs.kernel, sup_eq_left]
  exact IsClopen.connectedComponent_subset ⟨U.isClosed, U.isOpen⟩ U.zero_mem

theorem relative_theory [IsDominant p] (hX : IsRegular X) (hR : HasNumberModel R) :
    RelativeClassFieldTheory p g z :=
  ⟨hR, (arithmeticSequence_of_dominant p hX z).relative g,
    fun _ _ ht => TameCover.maximal_subcover p g hX z hR ht,
    fun N => relativeNorm_iff p g hX N hR, finite_relativeQuotient_of_isOpen p g hX⟩

end Relative

theorem isOpen_tameComponent :
    IsOpen (AddSubgroup.connectedComponentOfZero (TameClasses p) : Set (TameClasses p)) := by
  have hq : Topology.IsQuotientMap (relativeQuotient p p) :=
    QuotientAddGroup.isQuotientMap_mk _
  apply hq.isCoinducing.isOpen_preimage.mp
  change IsOpen (((AddSubgroup.connectedComponentOfZero (TameClasses p)).comap
    (relativeQuotient p p)) : Set (Classes p))
  rw [comap_relativeComponent]
  exact AddSubgroup.isOpen_mono (AddSubgroup.le_topologicalClosure _)
    (isOpen_wild_sup_component p)

variable [ConnectedSpace X] [Flat p] (hX : IsRegular X)
include hX

/-- **Theorem 8.12**, arithmetic case. A map to a regular connected
curve suffices. No smoothness condition on the generic fibre is needed. -/
theorem relative_arithmetic_reciprocity [ConnectedSpace R]
    (b : R ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType b] [QuasiCompact b] [IsSeparated b]
    (hR : IsRegular R) (hd : topologicalKrullDim R ≤ 1) :
    letI := integral_of_connected_regular hX
    RelativeClassFieldTheory p g z := by
  have := integral_of_connected_regular hX
  have := integral_of_connected_regular hR
  have := isNormal_of_isRegular R hR
  have := p.arithmetic_dominant
  have : IsDominant (g ≫ b) := by rw [specULiftZIsTerminal.hom_ext (g ≫ b) p]; infer_instance
  have := IsDominant.of_comp g b
  exact relative_theory p g z hX (b.exists_horizontal_open hd b.arithmetic_generic_nonclosed)

/-- **Theorem 8.3**, arithmetic case. The full relative theory at
the integer base together with finiteness on both sides. -/
theorem tame_arithmetic_reciprocity :
    letI := integral_of_connected_regular hX
    RelativeClassFieldTheory p p z ∧
      Finite (TameClasses p ⧸ AddSubgroup.connectedComponentOfZero (TameClasses p)) ∧
      Finite (RelativeAbelian p p z) := by
  have := integral_of_connected_regular hX
  have := p.arithmetic_dominant
  have h := relative_theory p p z hX hasNumberModel_integer
  have := h.finite _ (isOpen_tameComponent p)
  exact ⟨h, inferInstance, Finite.of_surjective _ h.sequence.componentEquiv.surjective⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
