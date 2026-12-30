/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeOpen
public import Nyll.ProCGroups.Abelian.NonarchimedeanQuotient

/-! # The relative reciprocity kernel and the degree-zero quotient -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian ClassFormation

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X R : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k))
    [Smooth p] [IsSeparated p] [QuasiCompact p] (g : X ⟶ R) (z : Spec (.of Ω) ⟶ X)

local notation "G" => RelativeAbelian p g z
local notation "A" => RelativeClasses p g
local notation "q" => relativeQuotient p g
local notation "d₀" => relativeDegree p g
local notation "ρ" => relativeReciprocity p g z
local notation "δ" => relativeProfiniteDegree p g z
local notation "δₐ" =>
  MonoidHom.toAdditiveLeft (ContinuousMonoidHom.toMonoidHom (relativeProfiniteDegree p g z))
local notation "D" => AddSubgroup.connectedComponentOfZero (RelativeClasses p g)
local notation "D₀" =>
  AddSubgroup.connectedComponentOfZero (AddMonoidHom.ker (relativeDegree p g))

instance nonarchimedean_relativeClasses : NonarchimedeanAddGroup A :=
  nonarchimedean_quotient _

/-- The obstruction to an integral degree on the relative tame fundamental group. -/
def relativeObstruction :
    Additive G →+ ZHat ⧸ (Int.castRingHom ZHat).toAddMonoidHom.range :=
  degreeModInt.comp δₐ

theorem relativeObstruction_surjective : Function.Surjective (relativeObstruction p g z) := by
  intro x
  obtain ⟨a, ha⟩ := degreeObstruction_surjective p z x
  exact ⟨Additive.ofMul (toRelative p g z a.toMul), ha⟩

/-- Relative reciprocity restricted to the two degree-zero parts. -/
def relativeReciprocityZero : (d₀).ker →+ (δₐ).ker :=
  degreeZeroRestriction d₀ ρ δ (relativeDegree_reciprocity p g z)

local notation "r" => relativeReciprocityZero p g z

theorem continuous_relativeReciprocityZero : Continuous r := by
  apply Continuous.subtype_mk
  exact (continuous_relativeReciprocity p g z).comp continuous_subtypeVal

theorem dense_relativeReciprocityZero : DenseRange r := by
  obtain ⟨a, ha⟩ := exists_positive_cycle p
  exact denseRange_degreeZeroRestriction d₀ ρ δ (relativeDegree_reciprocity p g z)
    (dense_relativeReciprocity p g z) (t := q (cycles p a))
    (by rwa [relativeDegree_mk, degree_cycles])

/-- Exactness and the topology in the geometric case of Kerz–Schmidt 8.12. -/
structure RelativeSequence : Prop where
  /-- The kernel is the full identity component. -/
  kernel : (ρ).ker = D
  /-- Integral degree characterizes the reciprocity image. -/
  exact : Function.Exact ρ (relativeObstruction p g z)
  /-- The cokernel is the profinite integers modulo the integers. -/
  surjective : Function.Surjective (relativeObstruction p g z)
  /-- Restricting to degree zero leaves the component unchanged. -/
  component : (D).comap (d₀).ker.subtype = D₀
  /-- The map on degree zero induces a topological isomorphism. -/
  degreeZero : ∃ e : ((d₀).ker ⧸ D₀) ≃ₜ+ (δₐ).ker, ∀ x : (d₀).ker,
    e (QuotientAddGroup.mk x) = r x

variable {p g z} (h : RelativeCorrespondence p g z)

include h

theorem RelativeCorrespondence.degree_zero (K : OpenAddSubgroup (d₀).ker) :
    Corresponds r K.toAddSubgroup := by
  have := compactSpace_degreeKernel δ
  obtain ⟨a, ha⟩ := exists_positive_cycle p
  exact corresponds_degree_zero ρ d₀ δₐ r (fun _ => rfl) h (continuous_relativeDegree p g)
    (t := q (cycles p a)) (by rwa [relativeDegree_mk, degree_cycles])
    (dense_relativeReciprocityZero p g z) K

theorem RelativeCorrespondence.kernel : (ρ).ker = D := by
  obtain ⟨a, ha⟩ := exists_positive_cycle p
  refine ker_eq_component_of_degree_corresponds ρ d₀ (continuous_relativeReciprocity p g z)
    (continuous_relativeDegree p g) (t := q (cycles p a))
    (by rwa [relativeDegree_mk, degree_cycles]) ?_ h
  intro x hx
  apply AddMonoidHom.mem_ker.mpr
  apply zHat_intCast_injective
  rw [← relativeDegree_reciprocity p g z, AddMonoidHom.mem_ker.mp hx, toMul_zero,
    map_one, toAdd_one, Int.cast_zero]

theorem RelativeCorrespondence.component : (D).comap (d₀).ker.subtype = D₀ := by
  have := nonarchimedean_subquotient (d₀).ker D₀
  let f := (⟨r, continuous_relativeReciprocityZero p g z⟩ : (d₀).ker →ₜ+ (δₐ).ker)
  have he := ker_eq_component_of_openSubgroups f (fun K => (h.degree_zero K).1.exists)
  rw [← h.kernel, ← he]
  ext a
  change ρ a.val = 0 ↔ r a = 0
  exact ⟨fun ha => Subtype.ext ha, fun ha => congrArg Subtype.val ha⟩

theorem RelativeCorrespondence.of_open_image (V : OpenAddSubgroup (δₐ).ker)
    (hv : V.toAddSubgroup ≤ (r).range) : RelativeSequence p g z := by
  obtain ⟨a, ha⟩ := exists_positive_cycle p
  have hs := surjective_of_corresponds (d₀).ker r (continuous_relativeReciprocityZero p g z)
    h.degree_zero V hv
  refine ⟨h.kernel, ?_, relativeObstruction_surjective p g z, h.component,
    exists_equiv_of_corresponds (d₀).ker r (continuous_relativeReciprocityZero p g z)
      h.degree_zero V hv⟩
  exact exact_of_surjective_degree_zero d₀ ρ δ (relativeDegree_reciprocity p g z)
    (dense_relativeReciprocity p g z) (t := q (cycles p a))
    (by rwa [relativeDegree_mk, degree_cycles]) hs

omit h in
theorem RelativeSequence.compact (he : RelativeSequence p g z) : CompactSpace ((d₀).ker ⧸ D₀) := by
  have := compactSpace_degreeKernel δ
  obtain ⟨e, _⟩ := he.degreeZero
  exact e.symm.toHomeomorph.compactSpace

end HigherDimensionalClassFieldTheory.Wiesend
