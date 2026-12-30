/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.FreeOrbit
public import Mathlib.RingTheory.RingHom.Etale
import StacksFrontier.RingTheory.Invariant.Inertia
import Mathlib.RingTheory.Adjoin.Tower

/-! # Étale quotients by finite free actions -/

@[expose] public section

noncomputable section

namespace MulSemiringAction

variable {G R : Type*} [Group G] [CommRing R] [MulSemiringAction G R]

variable [Finite G]

local notation "A" => FixedPoints.subring R G

/-- The inertia neighbourhood of Tag 0BST is an étale neighbourhood
in the original ring when nontrivial translates differ by units. -/
theorem HasUnitDifferences.etale (h : HasUnitDifferences G R) : Algebra.Etale A R := by
  let S := {b : R | Algebra.Etale A (Localization.Away b)}
  have hs : Ideal.span S = ⊤ := by
    by_contra htop
    obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ htop
    have : q.IsMaximal := hq
    let B := FixedPoints.subalgebra A R (q.inertia G)
    have hb : Function.Bijective B.val := by
      refine ⟨Subtype.val_injective, fun b ↦ ⟨⟨b, ?_⟩, rfl⟩⟩
      intro g
      change (g.val : G) • b = b
      have he : g.val = 1 := by
        by_contra hg
        obtain ⟨x, hx⟩ := h _ hg
        exact hq.ne_top (q.eq_top_of_isUnit_mem (Ideal.mem_inertia.mp g.property x) hx)
      rw [he, one_smul]
    let e := AlgEquiv.ofBijective B.val hb
    obtain ⟨g, hg, he⟩ := exists_etale_away_fixedPoints_inertia (G := G) q
    let b : B := ⟨g.val, g.property⟩
    have : Algebra.Etale A (Localization.Away b) := he
    let u : Localization.Away b ≃ₐ[A] Localization.Away (e b) :=
      IsLocalization.algEquivOfAlgEquiv (M := Submonoid.powers b) (T := Submonoid.powers (e b))
        _ _ e (Submonoid.map_powers e b)
    have hu : e b ∈ S := Algebra.Etale.of_equiv («A» := Localization.Away b) u
    exact hg (hle (Ideal.subset_span hu))
  apply RingHom.etale_algebraMap.mp
  apply RingHom.Etale.ofLocalizationSpanTarget (algebraMap A R) S hs
  intro b
  rw [← IsScalarTower.algebraMap_eq A R (Localization.Away b.val), RingHom.etale_algebraMap]
  exact b.property

theorem finite_over_invariants (G : Type*) [Group G] [Finite G] [MulSemiringAction G R]
    [Algebra.FiniteType ℤ R] : Module.Finite (FixedPoints.subring R G) R :=
  have : Algebra.IsInvariant (FixedPoints.subring R G) R G := ⟨fun x hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  Algebra.finite_iff_isIntegral_and_finiteType.mpr
    ⟨Algebra.IsInvariant.isIntegral _ R G,
      Algebra.FiniteType.of_restrictScalars_finiteType ℤ _ R⟩

/-- Artin–Tate for finite group invariants over the integers. -/
theorem finiteType_invariants (G R : Type*) [Group G] [Finite G] [CommRing R]
    [MulSemiringAction G R] [Algebra.FiniteType ℤ R] :
    Algebra.FiniteType ℤ (FixedPoints.subring R G) :=
  ⟨fg_of_fg_of_fg ℤ (FixedPoints.subring R G) R
    (Algebra.FiniteType.out (R := ℤ) («A» := R)) (finite_over_invariants (R := R) G).fg_top
    Subtype.val_injective⟩

end MulSemiringAction
