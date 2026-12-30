/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CharacterDescent
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.GeometricSubgroups
public import Nyll.GaloisCohomology.ProfiniteIntegers.DegreeZeroRestriction
import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # The geometric open subgroup correspondence and its degree-zero restriction -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ClassFormation

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p]
    [IsSeparated p] (z : Spec (.of Ω) ⟶ X)

local notation "B" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "ρ" => reciprocity p z
local notation "δ" =>
  MonoidHom.toAdditiveLeft (ContinuousMonoidHom.toMonoidHom (profiniteDegree p z))

/-- The open subgroup assertion of Kerz–Schmidt 8.6, with no
surjectivity assumption on the integral degree. -/
def OpenCorrespondence : Prop :=
  ∀ H : OpenAddSubgroup (Classes p), H.toAddSubgroup.map (degree p) ≠ ⊥ →
    Corresponds ρ H.toAddSubgroup

/-- For an individual open subgroup, only effectiveness of the associated
covering data and their quotients is required. -/
theorem corresponds_of_effective (hd : 0 < topologicalKrullDim X) (H : OpenAddSubgroup (Classes p))
    (hH : H.toAddSubgroup.map (degree p) ≠ ⊥)
    (he : let := QuotientAddGroup.discreteTopology H.isOpen
          (characterData p (quotient_torsion p H.toAddSubgroup H.isOpen hH)
            (QuotientAddGroup.mk' H.toAddSubgroup)
            QuotientAddGroup.continuous_mk).EffectiveQuotients z) :
    Corresponds ρ H.toAddSubgroup := by
  have := QuotientAddGroup.discreteTopology H.isOpen
  obtain ⟨ψ, ⟨hc, hψ⟩, _⟩ := existsUnique_character_of_effective p z
    (quotient_torsion p H.toAddSubgroup H.isOpen hH)
    (QuotientAddGroup.mk' H.toAddSubgroup) QuotientAddGroup.continuous_mk hd he
  exact corresponds_of_extension ρ H.toAddSubgroup (dense_reciprocity p z) ψ hc hψ

/-- The geometric deduction of Proposition 8.6 from Theorem 5.1. The
existence input is only about unlabelled abelian covering data. -/
theorem openCorrespondence_of_abelian_data (hd : 0 < topologicalKrullDim X)
    (heff : ∀ D : CoveringDatum p, D.IsAbelian → ∃ N : OpenNormalSubgroup π₁ᵉᵗ(z),
      D.Realizes N) : OpenCorrespondence p z := by
  intro H hH
  apply corresponds_of_effective p z hd H hH
  intro inst η _
  exact heff η.datum η.isAbelian

omit [QuasiCompact p] in
/-- In particular the geometric sequence for a class group with trivial
component gives the correspondence with the actual open subgroups. -/
theorem GeometricSequence.openCorrespondence (h : GeometricSequence p z) :
    OpenCorrespondence p z := by
  intro H hH
  have := (h.finite_quotient_iff H.toAddSubgroup H.isOpen).mpr hH
  have := QuotientAddGroup.discreteTopology H.isOpen
  obtain ⟨ψ, _, hψ⟩ := h.exists_quotient H.toAddSubgroup H.isOpen
  exact corresponds_of_extension ρ H.toAddSubgroup (dense_reciprocity p z)
    ψ.toMonoidHom.toAdditiveLeft ψ.continuous (AddMonoidHom.ext hψ)

/-- The map on degree-zero parts in the commutative diagram of §8. -/
def reciprocityZero : (degree p).ker →+ (δ).ker :=
  degreeZeroRestriction (degree p) ρ (profiniteDegree p z) (profiniteDegree_reciprocity p z)

omit [QuasiCompact p] [IsSeparated p] in
theorem continuous_reciprocityZero : Continuous (reciprocityZero p z) := by
  apply Continuous.subtype_mk
  exact (continuous_reciprocity p z).comp continuous_subtypeVal

omit [QuasiCompact p] in
/-- Density in degree zero holds for every smooth variety. -/
theorem dense_reciprocityZero : DenseRange (reciprocityZero p z) := by
  have : TotallyDisconnectedSpace B :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)
  obtain ⟨a, ha⟩ := exists_positive_cycle p
  exact denseRange_degreeZeroRestriction (degree p) ρ (profiniteDegree p z)
    (profiniteDegree_reciprocity p z) (dense_reciprocity p z)
    (t := cycles p a) (by rwa [degree_cycles])

variable {p z} (h : OpenCorrespondence p z)

include h

omit [QuasiCompact p] in
/-- Kerz–Schmidt 8.10 from the full open correspondence. -/
theorem OpenCorrespondence.degree_zero (K : OpenAddSubgroup (degree p).ker) :
    Corresponds (reciprocityZero p z) K.toAddSubgroup := by
  have := compactSpace_degreeKernel (profiniteDegree p z)
  obtain ⟨a, ha⟩ := exists_positive_cycle p
  exact corresponds_degree_zero ρ (degree p) δ (reciprocityZero p z) (fun _ ↦ rfl)
    h (continuous_degree p) (t := cycles p a) (by rwa [degree_cycles]) (dense_reciprocityZero p z) K

omit [IsSeparated p] in
/-- The connected component is precisely the full reciprocity kernel,
even before compactness is established. -/
theorem OpenCorrespondence.kernel :
    (ρ).ker = AddSubgroup.connectedComponentOfZero (Classes p) := by
  refine le_antisymm ?_ (component_le_reciprocity_ker p z)
  rw [component_eq_iInf]
  obtain ⟨a, ha⟩ := exists_positive_cycle p
  exact le_iInf (ker_le_open_of_correspondence ρ (degree p) h (continuous_degree p)
    (t := cycles p a) (by rwa [degree_cycles]) (reciprocity_ker_le_degree_ker p z))

end HigherDimensionalClassFieldTheory.Wiesend
