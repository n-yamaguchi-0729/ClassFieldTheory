/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceProperCorrection
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceReciprocityJets
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceMoving

/-! # Rational parameters with controlled divisors

Weak approximation gives a parameter at one prime that is a unit at a
finite set of other primes. A second approximation gives a modified
parameter whose pairing with the first is a multiple of a given integer
up to a symbol involving minus one.
-/

@[expose] public section

noncomputable section

universe u

open Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R] [IsDomain R]

local notation "F" => FractionRing R

/-- Fractions which are invertible at a given branch. -/
abbrev branchUnits (p : HeightOnePrime R) : Subgroup Fˣ :=
  DVR.principal F (⊤ : Ideal (At p))

theorem mem_branchUnits_iff (p : HeightOnePrime R) (u : Fˣ) :
    u ∈ branchUnits p ↔ p ∉ nonUnitPrimes u := by
  constructor
  · intro h
    obtain ⟨a, _, e⟩ := (DVR.mem_principal _ _ _).mp h
    exact fun hn => hn ⟨a, Units.ext e⟩
  · intro h
    obtain ⟨a, e⟩ := not_not.mp h
    exact (DVR.mem_principal _ _ _).mpr ⟨a, Submodule.mem_top, congrArg Units.val e⟩

variable [IsNoetherianRing R] [IsIntegrallyClosed R]

attribute [local instance] dvr

theorem exists_simple_parameter (S : Set (HeightOnePrime R)) (hs : S.Finite)
    (p : HeightOnePrime R) :
    ∃ (b : Fˣ) (t : At p), Irreducible t ∧ (b : F) = algebraMap (At p) F t ∧
      ∀ q ∈ S, q ≠ p → b ∈ branchUnits q := by
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (At p)
  let T := insert p S
  let : Finite T := (hs.insert p).to_subtype
  obtain ⟨b, hb⟩ := exists_boundary_unit T (fun _ => ⊤) (fun _ => top_ne_bot)
    (fun q => if q.val = p then DVR.uniformizer F hπ else 1)
  have h := hb ⟨p, Set.mem_insert _ _⟩
  rw [ite_eq_left rfl] at h
  obtain ⟨t, ht, e⟩ := DVR.exists_uniformizer_of_div _ _ hπ h
  refine ⟨b, t, ht, e, fun q hq hne => ?_⟩
  have he := hb ⟨q, Set.mem_insert_of_mem _ hq⟩
  rwa [ite_eq_right hne, div_one] at he

variable (J : Ideal R) (hJ : J ≠ ⊥)

include hJ in
theorem exists_correction_function (S : Set (HeightOnePrime R)) (hs : S.Finite)
    (p : HeightOnePrime R) (b : Fˣ) :
    ∃ g ∈ branchUnits p, ∀ q ∈ S, q ≠ p → ∀ m : ℕ, 0 < m →
      ∀ d : Fˣ, (d : F) = (b : F) + (g : F) ^ m →
        b / d ∈ DVR.principal F (J.map (algebraMap R (At q))) := by
  classical
  choose a ha using fun q : HeightOnePrime R =>
    DVR.exists_correction_precision (At q) F _ (branchLocalization_ne_bot J hJ q) b
  let T := insert p S
  let : Finite T := (hs.insert p).to_subtype
  obtain ⟨g, hg⟩ := exists_boundary_unit T (fun _ => ⊤) (fun _ => top_ne_bot)
    (fun q => if q.val = p then 1 else a q.val)
  refine ⟨g, ?_, fun q hq hne => ha q g ?_⟩
  · have h := hg ⟨p, Set.mem_insert _ _⟩
    rwa [ite_eq_left rfl, div_one] at h
  · have h := hg ⟨q, Set.mem_insert_of_mem _ hq⟩
    rwa [ite_eq_right hne] at h

include hJ in
theorem exists_simple_correction (p : InteriorPrime J) (u b : Fˣ)
    {t : At p.val} (ht : Irreducible t) (eb : (b : F) = algebraMap (At p.val) F t)
    (m : ℕ) (hm : 0 < m) :
    ∃ (w g : Fˣ) (n : ℤ), (w : F) * ((b : F) + (g : F) ^ m) = b ∧
      (∀ q : boundaryPrimes J, w ∈ DVR.principal F (J.map (algebraMap R (At q.val)))) ∧
      u / w ^ n ∈ branchUnits p.val ∧
      ∀ q ∈ nonUnitPrimes b, q ≠ p.val → w ∈ branchUnits q := by
  let S := boundaryPrimes J ∪ nonUnitPrimes b
  have hs : S.Finite := (boundaryPrimes_finite J hJ).union (nonUnitPrimes_finite b)
  obtain ⟨g, hg, h⟩ := exists_correction_function J hJ S hs p.val b
  obtain ⟨d, hd, ed⟩ := DVR.exists_regular_sum ht.not_isUnit eb hg m
  obtain ⟨n, hn⟩ := DVR.exists_div_zpow_regular ht eb hd u
  refine ⟨b / d, g, n, ?_, ?_, hn, ?_⟩
  · rw [← ed, Units.val_div_eq_div_val, div_mul_cancel₀ _ d.ne_zero]
  · intro q
    exact h q.val (Or.inl q.property) (fun e => p.property (e ▸ q.property)) m hm d ed
  · intro q hq hne
    exact DVR.principal_mono _ le_top (h q (Or.inr hq) hne m hm d ed)

end AlgebraicGeometry.RingMilnor.Surface
