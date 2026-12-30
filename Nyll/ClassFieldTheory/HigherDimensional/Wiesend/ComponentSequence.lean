/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenCorrespondence
public import Nyll.GaloisCohomology.ProfiniteIntegers.DegreeZeroSequence
public import Nyll.ProCGroups.Abelian.DegreeComponent
import Nyll.ProCGroups.ProC.Quotients.ClosedNormal

/-! # The full geometric sequence modulo the connected component -/

public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian ClassFormation

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p]
    (z : Spec (.of Ω) ⟶ X)

local notation "B" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "ρ" => reciprocity p z
local notation "r" => reciprocityZero p z
local notation "D" => AddSubgroup.connectedComponentOfZero (Classes p)
local notation "D₀" => AddSubgroup.connectedComponentOfZero (AddMonoidHom.ker (degree p))
local notation "δ" =>
  MonoidHom.toAdditiveLeft (ContinuousMonoidHom.toMonoidHom (profiniteDegree p z))

/-- The exact sequence and the topological isomorphism in Kerz–Schmidt 8.2,
with the actual, possibly nontrivial, connected component. -/
structure ComponentSequence : Prop where
  /-- The first nontrivial term is the full kernel. -/
  kernel : (ρ).ker = D
  /-- Integral arithmetic degree characterizes the image. -/
  exact : Function.Exact ρ (degreeObstruction p z)
  /-- Every coset modulo integral degree occurs. -/
  surjective : Function.Surjective (degreeObstruction p z)
  /-- The same component occurs before and after restriction to degree zero. -/
  component : (D).comap (degree p).ker.subtype = D₀
  /-- The separated degree-zero part is identified by reciprocity. -/
  degreeZero : ∃ e : ((degree p).ker ⧸ D₀) ≃ₜ+ (δ).ker, ∀ x : (degree p).ker,
    e (QuotientAddGroup.mk x) = r x

variable {p z} [QuasiCompact p] [IsSeparated p] (h : OpenCorrespondence p z)

include h in
/-- The open subgroup correspondence already identifies the two
components, without a hypothesis on the size of a curve image. -/
theorem OpenCorrespondence.component :
    (D).comap (degree p).ker.subtype = D₀ := by
  have : TotallyDisconnectedSpace B :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)
  have := nonarchimedean_subquotient (degree p).ker D₀
  let f := (⟨r, continuous_reciprocityZero p z⟩ : (degree p).ker →ₜ+ (δ).ker)
  have he := ker_eq_component_of_openSubgroups f (fun K ↦ (h.degree_zero K).1.exists)
  rw [← h.kernel, ← he]
  ext a
  change ρ a.val = 0 ↔ r a = 0
  exact ⟨fun ha ↦ Subtype.ext ha, fun ha ↦ congrArg Subtype.val ha⟩

include h in
/-- An open subgroup of the geometric target in the image suffices for
exactness of the entire sequence. -/
theorem OpenCorrespondence.of_open_image (V : OpenAddSubgroup (δ).ker)
    (hv : V.toAddSubgroup ≤ (r).range) : ComponentSequence p z := by
  have : TotallyDisconnectedSpace B :=
    ProCGroups.totallyDisconnectedSpace_quotient_closedNormal
      (Subgroup.closedCommutator π₁ᵉᵗ(z)) (Subgroup.isClosed_closedCommutator _)
  obtain ⟨a, ha⟩ := exists_positive_cycle p
  have hs := surjective_of_corresponds (degree p).ker r (continuous_reciprocityZero p z)
    h.degree_zero V hv
  refine ⟨h.kernel, ?_, degreeObstruction_surjective p z, h.component,
    exists_equiv_of_corresponds (degree p).ker r (continuous_reciprocityZero p z)
      h.degree_zero V hv⟩
  exact exact_of_surjective_degree_zero (degree p) ρ (profiniteDegree p z)
    (profiniteDegree_reciprocity p z) (dense_reciprocity p z)
    (t := cycles p a) (by rwa [degree_cycles]) hs

omit [QuasiCompact p] [IsSeparated p] in
/-- Compactness in the quotient topology of the degree-zero group. -/
theorem ComponentSequence.compact (he : ComponentSequence p z) :
    CompactSpace ((degree p).ker ⧸ D₀) := by
  have := compactSpace_degreeKernel (profiniteDegree p z)
  obtain ⟨e, _⟩ := he.degreeZero
  exact e.symm.toHomeomorph.compactSpace

end HigherDimensionalClassFieldTheory.Wiesend
