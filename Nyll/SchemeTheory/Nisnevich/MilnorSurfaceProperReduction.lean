/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceSimpleParameter
public import Nyll.SchemeTheory.Nisnevich.MilnorSemilocalBoundary

/-! # Removing common components over a normal domain

Vanishing for pairs without common components suffices for an arbitrary
pair satisfying the boundary conditions. Weak approximation prescribes
a simple zero at one common component. A Steinberg correction removes
this simple zero from the first entry. Successively dividing the second
entry by powers of these parameters removes all common components.
-/

@[expose] public section

noncomputable section

universe u v

open Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] [IsDomain R]

local notation "F" => FractionRing R

theorem neg_one_mem_branchUnits (p : HeightOnePrime R) : -1 ∈ branchUnits p :=
  (DVR.mem_principal _ _ _).mpr ⟨-1, Submodule.mem_top, by
    rw [Units.val_neg, Units.val_one, map_neg, map_one, Units.val_neg, Units.val_one]⟩

variable [IsNoetherianRing R] [IsIntegrallyClosed R] (J : Ideal R) (hJ : J ≠ ⊥)
    {A : Type v} [AddCommGroup A] (φ : K (FractionRing R) 2 →+ A)
    {m : ℕ} (hm : 0 < m) (ht : ∀ a : A, m • a = 0)

attribute [local instance] dvr

/-- Vanishing on the admissible pairs with no common prime component. -/
def VanishesOnProperPairs : Prop :=
  ∀ u b : Fˣ, (∀ p : boundaryPrimes J, u ∈ DVR.principal F (J.map (algebraMap R (At p.val)))) →
    (∀ p : boundaryPrimes J, b ∈ branchUnits p.val) →
    (∀ p ∈ nonUnitPrimes u, p ∉ nonUnitPrimes b) → φ (fieldPair u b) = 0

variable (h : VanishesOnProperPairs J φ)

include hJ hm ht h in
theorem vanishes_on_simple_parameter (p : InteriorPrime J) {u b : Fˣ}
    (hu : ∀ q : boundaryPrimes J, u ∈ DVR.principal F (J.map (algebraMap R (At q.val))))
    (hb : ∀ q : boundaryPrimes J, b ∈ branchUnits q.val)
    (hu' : ∀ q ∈ nonUnitPrimes u, q ≠ p.val → b ∈ branchUnits q)
    {t : At p.val} (hπ : Irreducible t) (eb : (b : F) = algebraMap (At p.val) F t) :
    φ (fieldPair u b) = 0 := by
  obtain ⟨w, g, n, ew, hw, hn, hw'⟩ := exists_simple_correction J hJ p u b hπ eb m hm
  have hneg := h w (-1) hw (fun q => neg_one_mem_branchUnits q.val)
    (fun q _ => (mem_branchUnits_iff _ _).mp (neg_one_mem_branchUnits q))
  have hz := fieldPair_correction φ ht ew hneg
  have ha (q : boundaryPrimes J) :
      u / w ^ n ∈ DVR.principal F (J.map (algebraMap R (At q.val))) :=
    Subgroup.div_mem _ (hu q) (Subgroup.zpow_mem _ (hw q) n)
  have hd (q : HeightOnePrime R) (hq : q ∈ nonUnitPrimes (u / w ^ n)) :
      q ∉ nonUnitPrimes b := by
    intro he
    apply (mem_branchUnits_iff q _).mp _ hq
    by_cases e : q = p.val
    · subst q
      exact hn
    have hq' : q ∉ nonUnitPrimes u :=
      fun h => (mem_branchUnits_iff q b).mp (hu' q h e) he
    exact Subgroup.div_mem _ ((mem_branchUnits_iff q _).mpr hq')
      (Subgroup.zpow_mem _ (hw' q he e) _)
  have h' := h _ _ ha hb hd
  rwa [fieldPair_div_left, fieldPair_zpow_left, map_sub, map_zsmul, hz, smul_zero, sub_zero] at h'

include hJ hm ht h in
theorem vanishes_on_boundary_pairs {u b : Fˣ}
    (hu : ∀ p : boundaryPrimes J, u ∈ DVR.principal F (J.map (algebraMap R (At p.val))))
    (hb : ∀ p : boundaryPrimes J, b ∈ branchUnits p.val) :
    φ (fieldPair u b) = 0 := by
  let S := nonUnitPrimes u
  have hs : S.Finite := nonUnitPrimes_finite u
  suffices H : ∀ b : Fˣ, (∀ p : boundaryPrimes J, b ∈ branchUnits p.val) →
      (∀ q ∈ S, q ∉ S → b ∈ branchUnits q) → φ (fieldPair u b) = 0 from
    H b hb (fun _ h h' => (h' h).elim)
  refine Set.Finite.induction_on_subset (motive := fun T _ => ∀ b : Fˣ,
    (∀ p : boundaryPrimes J, b ∈ branchUnits p.val) →
    (∀ q ∈ S, q ∉ T → b ∈ branchUnits q) → φ (fieldPair u b) = 0) S hs ?_ ?_
  · intro v hv he
    exact h u v hu hv (fun q hq => (mem_branchUnits_iff q _).mp (he q hq (Set.notMem_empty _)))
  · intro p T hp _ _ ih v hv he
    have hp' : ¬ J ≤ p.val.asIdeal := fun h =>
      (mem_branchUnits_iff p _).mp (DVR.principal_mono _ le_top (hu ⟨p, h⟩)) hp
    obtain ⟨c, t, hπ, ec, hc⟩ := exists_simple_parameter (S ∪ boundaryPrimes J)
      (hs.union (boundaryPrimes_finite _ hJ)) p
    have hcb (q : boundaryPrimes J) : c ∈ branchUnits q.val :=
      hc q.val (Or.inr q.property) (fun e => hp' (e ▸ q.property))
    have hzero := vanishes_on_simple_parameter J hJ φ hm ht h ⟨p, hp'⟩ hu hcb
      (fun q hq => hc q (Or.inl hq)) hπ ec
    obtain ⟨n, hn⟩ := DVR.exists_div_zpow_regular hπ ec (Subgroup.one_mem _) v
    rw [div_one] at hn
    have he' (q : HeightOnePrime R) (hq : q ∈ S) (hne : q ∉ T) :
        v / c ^ n ∈ branchUnits q := by
      by_cases e : q = p
      · subst q
        exact hn
      exact Subgroup.div_mem _ (he q hq (fun H => H.elim e hne))
        (Subgroup.zpow_mem _ (hc q (Or.inl hq) e) n)
    have hz := ih _ (fun q => Subgroup.div_mem _ (hv q) (Subgroup.zpow_mem _ (hcb q) n)) he'
    rwa [fieldPair_div_right, fieldPair_zpow_right, map_sub, map_zsmul, hzero, smul_zero,
      sub_zero] at hz

include hJ hm ht h in
theorem ker_modulusMap_le_ker_of_proper_pairs : (modulusMap J 2).ker ≤ φ.ker := by
  let : Finite (boundaryPrimes J) := (boundaryPrimes_finite _ hJ).to_subtype
  unfold modulusMap
  rw [boundaryMap_ker_eq_closure _ _ (fun p => branchLocalization_ne_bot _ hJ p.val)]
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨u, b, hu, hb, rfl⟩
  exact vanishes_on_boundary_pairs J hJ φ hm ht h hu hb

end AlgebraicGeometry.RingMilnor.Surface
