/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceTame
public import StacksFrontier.AlgebraicGeometry.Chow.KeyLemma.TameSymbolReciprocityFraction
public import Mathlib.Data.DFinsupp.BigOperators
public import Mathlib.Order.Filter.Cofinite

/-! # The finite family of height-one residues

For a Noetherian normal domain the Milnor residue at each height-one
prime is the residue of its discrete valuation ring. Only finitely many
such residues are nonzero, as a fraction is a unit at almost all primes.
-/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow Filter

namespace AlgebraicGeometry.RingMilnor.Surface

variable {R : Type u} [CommRing R]

/-- The local ring at the generic point of a prime divisor. -/
abbrev At (p : HeightOnePrime R) := Localization.AtPrime p.val.asIdeal

/-- The function field of the prime divisor, using the residue field
of the localization as its fraction-field model. -/
abbrev Kappa (p : HeightOnePrime R) := ResidueField (At p)

/-- Canonical comparison to the literal fraction field of the quotient. -/
def fractionEquiv (p : HeightOnePrime R) :
    FractionRing (R ⧸ p.val.asIdeal) ≃ₐ[R ⧸ p.val.asIdeal] Kappa p :=
  FractionRing.algEquiv _ _

/-- The direct sum of the multiplicative groups of prime divisors. -/
abbrev Residues (R : Type u) [CommRing R] := Π₀ p : HeightOnePrime R, Additive (Kappa p)ˣ

open scoped Classical in
/-- Insert a single component into the direct sum. -/
def single (p : HeightOnePrime R) : Additive (Kappa p)ˣ →+ Residues R :=
  DFinsupp.singleAddHom (fun q : HeightOnePrime R => Additive (Kappa q)ˣ) p

@[simp]
theorem single_apply (p : HeightOnePrime R) (x : Additive (Kappa p)ˣ) :
    single p x p = x := by
  classical
  exact DFinsupp.single_eq_same (β := fun q : HeightOnePrime R => Additive (Kappa q)ˣ)

theorem single_apply_ne {p q : HeightOnePrime R} (h : p ≠ q) (x : Additive (Kappa p)ˣ) :
    single p x q = 0 := by
  classical
  exact DFinsupp.single_eq_of_ne (β := fun q : HeightOnePrime R => Additive (Kappa q)ˣ) h.symm

variable [IsDomain R] [IsNoetherianRing R]

local notation "F" => FractionRing R

omit [IsNoetherianRing R] in
/-- An integral element outside a prime represents the corresponding
unit of the localization. -/
theorem exists_unitInField (p : HeightOnePrime R) (a : nonZeroDivisors R)
    (ha : (a : R) ∉ p.val.asIdeal) :
    ∃ u : (At p)ˣ, DVR.unitInField (At p) F u = regularFractionUnit a := by
  have hu := isUnit_toLocalizationNonZeroDivisor p.val.asIdeal a ha
  refine ⟨hu.unit, ?_⟩
  exact (Units.ext (regularFractionUnit_val (toLocalizationNonZeroDivisor p.val.asIdeal a)).symm
    ).trans (regularFractionUnit_toLocalizationNonZeroDivisor p a)

/-- A fraction is a local unit away from the finitely many divisors
of a numerator and denominator. -/
theorem eventually_unitInField (x : (F)ˣ) :
    ∀ᶠ p : HeightOnePrime R in cofinite, ∃ u : (At p)ˣ, DVR.unitInField (At p) F u = x := by
  obtain ⟨a, b, rfl⟩ := exists_presentation_fractionRing x
  filter_upwards [(finite_heightOnePrime_mem a.property).eventually_cofinite_notMem,
    (finite_heightOnePrime_mem b.property).eventually_cofinite_notMem] with p ha hb
  obtain ⟨u, hu⟩ := exists_unitInField p a ha
  obtain ⟨v, hv⟩ := exists_unitInField p b hb
  exact ⟨u * v⁻¹, by rw [map_mul, map_inv, hu, hv]⟩

variable [IsIntegrallyClosed R]

theorem dvr (p : HeightOnePrime R) : IsDiscreteValuationRing (At p) :=
  isDiscreteValuationRing_localization_of_height_eq_one p.val.asIdeal p.property

attribute [local instance] dvr

/-- The genuine degree-two Milnor residue of a prime divisor, followed
by the one-symbol isomorphism with units in its function field. -/
def residueAt (p : HeightOnePrime R) : K F 2 →+ Additive (Kappa p)ˣ :=
  toUnits.comp (tameResidue (At p) F 1)

theorem residueAt_units (p : HeightOnePrime R) (a : Fin 2 → (At p)ˣ) :
    residueAt p (symbol (DVR.unitInField (At p) F ∘ a)) = 0 := by
  rw [residueAt, AddMonoidHom.comp_apply, tameResidue_units, map_zero]

theorem residueAt_uniformizer (p : HeightOnePrime R) {π : At p} (hπ : Irreducible π)
    (a : Fin 1 → (At p)ˣ) :
    residueAt p (symbol (Fin.cons (DVR.uniformizer F hπ) (DVR.unitInField (At p) F ∘ a))) =
      Additive.ofMul (DVR.residueUnit (At p) (a 0)) := by
  rw [residueAt, AddMonoidHom.comp_apply, tameResidue_uniformizer F hπ, toUnits_symbol]
  rfl

theorem eventually_residueAt_symbol (a : Fin 2 → (F)ˣ) :
    ∀ᶠ p : HeightOnePrime R in cofinite, residueAt p (symbol a) = 0 := by
  filter_upwards [eventually_unitInField (a 0), eventually_unitInField (a 1)] with p hp hq
  obtain ⟨x, hx⟩ := hp
  obtain ⟨y, hy⟩ := hq
  have he : DVR.unitInField (At p) F ∘ ![x, y] = a := by
    funext i
    fin_cases i
    · exact hx
    · exact hy
  rw [← he, residueAt_units]

/-- Every Milnor class has finite ramification support. -/
theorem finite_residueAt_support (x : K F 2) :
    {p : HeightOnePrime R | residueAt p x ≠ 0}.Finite := by
  let H : AddSubgroup (K F 2) :=
    { carrier := {z | ∀ᶠ p : HeightOnePrime R in cofinite, residueAt p z = 0}
      zero_mem' := by
        change ∀ᶠ p : HeightOnePrime R in cofinite, residueAt p 0 = 0
        exact Eventually.of_forall fun p => map_zero _
      add_mem' := by
        intro x y hx hy
        change ∀ᶠ p : HeightOnePrime R in cofinite, residueAt p (x + y) = 0
        filter_upwards [hx, hy] with p hx hy
        rw [map_add, hx, hy, add_zero]
      neg_mem' := by
        intro x hx
        change ∀ᶠ p : HeightOnePrime R in cofinite, residueAt p (-x) = 0
        filter_upwards [hx] with p hx
        rw [map_neg, hx, neg_zero] }
  have he : QuotientAddGroup.mk' H = 0 := by
    apply hom_ext
    exact fun a => (QuotientAddGroup.eq_zero_iff _).mpr (eventually_residueAt_symbol a)
  exact (QuotientAddGroup.eq_zero_iff (N := H) x).mp (DFunLike.congr_fun he x)

/-- The sum of all tame residues, with genuine finite support. -/
def residues (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] : K (FractionRing R) 2 →+ Residues R where
  toFun x :=
    let s := finite_residueAt_support x
    ⟨fun p => residueAt p x, Trunc.mk ⟨s.toFinset.val, fun _ =>
      or_iff_not_imp_right.mpr (fun h => s.mem_toFinset.mpr h)⟩⟩
  map_zero' := DFinsupp.ext fun p => map_zero (residueAt p)
  map_add' x y := DFinsupp.ext fun p => map_add (residueAt p) x y

@[simp]
theorem residues_apply (x : K F 2) (p : HeightOnePrime R) :
    residues R x p = residueAt p x := rfl

end AlgebraicGeometry.RingMilnor.Surface
