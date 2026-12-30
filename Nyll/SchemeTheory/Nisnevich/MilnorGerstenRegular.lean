/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorGerstenIntegral
public import Nyll.SchemeTheory.Nisnevich.MilnorTameExact

/-! # The last residue along a regular parameter divisor

On the distinguished regular branch the boundary is the ordinary tame
residue of a discrete valuation ring. Its target is the Milnor group
of the residue field of the surface.
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten

variable {R : Type u} [CommRing R] [IsLocalRing R]

/-- Quotienting by a prime ideal does not change the residue field at the closed point. -/
def branchResidueEquiv (p : HeightOnePrime R) [IsLocalRing (R ⧸ p.val.asIdeal)] :
    ResidueField R ≃+* ResidueField (R ⧸ p.val.asIdeal) := by
  let π := Ideal.Quotient.mk p.val.asIdeal
  let : IsLocalHom π := IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
  refine RingEquiv.ofBijective (ResidueField.map π) ⟨(ResidueField.map π).injective, ?_⟩
  intro a
  obtain ⟨b, rfl⟩ := residue_surjective a
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact ⟨residue R r, rfl⟩

@[simp]
theorem branchResidueEquiv_residue (p : HeightOnePrime R) [IsLocalRing (R ⧸ p.val.asIdeal)]
    (r : R) :
    branchResidueEquiv p (residue R r) =
      residue (R ⧸ p.val.asIdeal) (Ideal.Quotient.mk p.val.asIdeal r) := rfl

variable [IsDomain R] [IsNoetherianRing R] (f : ParameterFlag R) (n : ℕ)

/-- The contribution of the regular branch to the last differential. -/
def regularBoundary : K (Kappa f.branch) (n + 1) →+ K (ResidueField R) n :=
  let : IsDiscreteValuationRing (R ⧸ f.branch.val.asIdeal) := f.dvr
  (map (branchResidueEquiv f.branch).symm.toRingHom n).comp
    (tameResidue (R ⧸ f.branch.val.asIdeal) (Kappa f.branch) n)

theorem regularBoundary_surjective : Function.Surjective (regularBoundary f n) := by
  let : IsDiscreteValuationRing (R ⧸ f.branch.val.asIdeal) := f.dvr
  exact (map_surjective_of_localHom (branchResidueEquiv f.branch).symm.toRingHom
    (branchResidueEquiv f.branch).symm.surjective n).comp
      (tameResidue_surjective (R ⧸ f.branch.val.asIdeal) (Kappa f.branch) n)

theorem regularBoundary_ker :
    (regularBoundary f n).ker =
      (map (algebraMap (R ⧸ f.branch.val.asIdeal) (Kappa f.branch)) (n + 1)).range := by
  let : IsDiscreteValuationRing (R ⧸ f.branch.val.asIdeal) := f.dvr
  let e := branchResidueEquiv f.branch
  have h : Function.LeftInverse (map e.toRingHom n) (map e.symm.toRingHom n) := by
    intro x
    rw [← AddMonoidHom.comp_apply, ← map_comp, RingEquiv.toRingHom_comp_symm_toRingHom,
      map_id, AddMonoidHom.id_apply]
  rw [← tameResidue_ker]
  ext z
  rw [AddMonoidHom.mem_ker, AddMonoidHom.mem_ker, regularBoundary, AddMonoidHom.comp_apply]
  exact map_eq_zero_iff _ h.injective

theorem single_mem_of_regularBoundary_eq_zero [UniqueFactorizationMonoid R]
    {z : K (Kappa f.branch) (n + 1)} (hz : regularBoundary f n z = 0) :
    single f.branch n z ∈ (residues R n).range := by
  rw [← AddMonoidHom.mem_ker, regularBoundary_ker] at hz
  obtain ⟨a, rfl⟩ := hz
  exact single_map_mem_range _ _

end AlgebraicGeometry.RingMilnor.Surface.Gersten
