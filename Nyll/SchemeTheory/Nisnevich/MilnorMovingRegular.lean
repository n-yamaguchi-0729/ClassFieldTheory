/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorMovingContraction
import StacksFrontier.AlgebraicGeometry.SemilocalFibre.Basic

/-! # Moving the section coefficient over a regular curve in the base -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface.Moving

variable {T : Type u} [CommRing T] [IsDomain T] [IsNoetherianRing T]
    (p : HeightOnePrime T) {n : ℕ} {d : T}

local notation "F" => FractionRing T

open IsRegularLocalRing Stacks.RingTheory.SemilocalModuleFinite

variable {R S E : Type u} [CommRing R] [IsLocalRing R] [Algebra R T] [Module.Finite R T]
    [CommRing S] [IsDedekindDomain S] [Field E] [Algebra S E] [IsFractionRing S E]
    (D : Type u) [CommRing D] [IsDomain D] [IsDiscreteValuationRing D]
    [Algebra D S] [Algebra.IsIntegral D S] (hin : Function.Injective (algebraMap D S))
    (i : S →+* T) (g : T →+* E) (hg : RingHom.ker g = p.val.asIdeal)
    (hi : ∀ a : S, g (i a) = algebraMap S E a)
    (s : Set R) (hs : RegularSection (Ideal.span s) 1)
    (he : Ideal.sectionEquations i g (algebraMap R T) s = ⊥)

include hin hg hi hs he in
/-- The moving relation on a finite surface cut out by fixing coordinates
over a Dedekind domain. All other nonzero contributions lie over the
same regular curve, with no smoothness condition on the original section. -/
theorem exists_residues_over_curve
    (h : ∀ (m : Ideal T) [m.IsMaximal],
      (p.val.asIdeal.map (algebraMap T (Localization.AtPrime m))).IsPrincipal)
    (z : K (Kappa p) (n + 1)) :
    ∃ b : K F (n + 2), divisorResidue p (n + 1) b = z ∧
      ∀ q : HeightOnePrime T, q ≠ p → divisorResidue q (n + 1) b ≠ 0 →
        q.val.asIdeal.under R = Ideal.span s := by
  have := finite_maximalSpectrum_of_moduleFinite_of_isLocalRing R T
  have hι : Function.Injective i := fun a b e =>
    IsFractionRing.injective S E ((hi a).symm.trans ((congrArg g e).trans (hi b)))
  let ι := (algebraMap T F).comp i
  have hι' : Function.Injective ι := (IsFractionRing.injective T F).comp hι
  let j : E →+* F := IsFractionRing.lift hι'
  have hj (a : S) : j (algebraMap S E a) = algebraMap T F (i a) :=
    IsFractionRing.lift_algebraMap hι' _
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible D
  have hn : i (algebraMap D S π) ≠ 0 :=
    (map_ne_zero_iff _ hι).mpr ((map_ne_zero_iff _ hin).mpr hπ.ne_zero)
  have hv := finite_vertical i (show π ∈ maximalIdeal D from hπ.not_isUnit) hn
  obtain ⟨b, hb, ha⟩ := exists_residues_on_incident p i g hg hi j hj h hv z
  refine ⟨b, hb, fun q hq hne => ?_⟩
  obtain ⟨h₁, h₂⟩ := ha q hq hne
  exact (comap_incident p i g hg hi (algebraMap R T) (algebraMap_isIntegral_iff.mpr
    inferInstance) s hs he q hq h₁ h₂).symm

end AlgebraicGeometry.RingMilnor.Surface.Moving
