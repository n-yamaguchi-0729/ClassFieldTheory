/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.PrimaryGluing
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.AbelianRealization
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.OpenHorizontal

/-! # A single test curve detects all primary realizations -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

local notation "ξ₀" F:max => Spec.algebraMap F (SeparableClosure F)

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable {p} {D : SplittingRule X} {Y T : Scheme.{u}}
    {L Ω : Type u} [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]

open ProCGroups.Abelian ProCGroups.ProC.OpenNormalSubgroup

local notation "Ab" => TopologicalAbelianization.mk
local notation "mkₐ" => TopologicalAbelianization.mkₜ

theorem primary_assembly [IsIntegral X] [IsIntegral Y] (h : D.HasPoints)
    (z : Spec (.of Ω) ⟶ X) (y : Spec (.of L) ⟶ Y) (i : Y ⟶ X)
    (hd : Dense (fieldFrobeniusElements y))
    {K : OpenNormalSubgroup π₁ᵉᵗ(y)} (hk : (D.pull i).Fits K)
    {B : Type*} [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B] [T2Space B]
    (δ : TopologicalAbelianization π₁ᵉᵗ(z) →ₜ* B)
    (ho : IsOpen (Set.range (δ.comp (abelianFundamentalGroupHom y i z))))
    (U : OpenNormalSubgroup π₁ᵉᵗ(z))
    (he : ∀ ℓ : ℕ, ℓ.Prime → ∃ N : OpenNormalSubgroup π₁ᵉᵗ(z),
      (D.primary ℓ).Fits N ∧ (U ≤ N ∨ (δ.comp (mkₐ _)).toMonoidHom.ker ≤ N.toSubgroup)) :
    D.Realizable := by
  let ψ := δ.comp (abelianFundamentalGroupHom y i z)
  let φ := δ.comp (mkₐ _)
  have hψ : IsOpen (Set.range (ψ.comp (mkₐ _))) := by
    change IsOpen (Set.range (ψ ∘ Ab π₁ᵉᵗ(y)))
    rw [(TopologicalAbelianization.surjective_mk _).range_comp ψ]
    exact ho
  apply SplittingRule.HasPoints.of_primary_image h φ _ hψ K U
  intro ℓ hℓ
  obtain ⟨N, hn, hu⟩ := he ℓ hℓ
  refine ⟨N, hn, hu.imp_right ?_⟩
  intro hker a b hb hab
  let s := (nonempty_fiber_iso (y ≫ i) z).some
  have hm : ((D.primary ℓ).pull i).Fits (coverSubgroup N i y s) := hn.pull i y s
  have hle : K ≤ coverSubgroup N i y s := by
    apply SplittingRule.Fits.le hm hd
    intro F _ _ x g hg hK
    exact (h.splits_iff_all_primary (x ≫ i)).mp ((hk _ hg).mp hK) ℓ hℓ
  let c := s.conjAut (fundamentalGroupHom i y b)
  have hc : c ∈ N := hle hb
  have heq : φ a = φ c := by
    change φ a = δ (abelianFundamentalGroupHom y i z (Ab _ b)) at hab
    rw [abelianFundamentalGroupHom_mk _ _ _ s] at hab
    exact hab
  have hdiv : a / c ∈ N := hker (show φ (a / c) = 1 by rw [map_div, heq, div_self'])
  change a ∈ N.toSubgroup
  simpa only [div_mul_cancel] using N.toSubgroup.mul_mem hdiv hc

/-- All primes together, as soon as one normalized curve has open image. -/
theorem AbelianDatum.realizable_of_open_curve [IsIntegral X] [IsNormal X]
    (h : AbelianDatum p D) (z : Spec (.of Ω) ⟶ X) (C : ClosedCurve p)
    (ho : IsOpen (Set.range (abelianFundamentalGroupHom C.model.generic C.inclusion z)))
    (he : ∀ ℓ : ℕ, ℓ.Prime → (D.primary ℓ).Realizable) : D.Realizable := by
  apply primary_assembly h.points z C.model.generic C.inclusion
    (dense_fieldFrobeniusElements_normal C.base _) (h.fits_curve C)
    (ContinuousMonoidHom.id _) ho ⊤
  intro ℓ hℓ
  obtain ⟨N, hn⟩ := he ℓ hℓ _ z
  refine ⟨N, hn, Or.inr ?_⟩
  have ha := (h.primary hℓ).abelian_realization hn
  let : CommGroup (π₁ᵉᵗ(z) ⧸ N.toSubgroup) := { mul_comm := ha.is_comm.comm }
  intro a ha
  change Ab _ a = 1 at ha
  apply quotientProj_eq_one_iff.mp
  rw [← TopologicalAbelianization.lift_apply_mk (quotientProj N), ha, map_one]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
