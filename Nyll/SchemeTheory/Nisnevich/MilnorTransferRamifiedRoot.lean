/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferPair

/-!
# An integral polynomial for a ramified uniformizer

With trivial residue extension, the norm of a uniformizer has order one.
This rules out a scalar uniformizer, so at prime degree it is a generator.
Reduction of the conjugate formula makes its minimal polynomial a pure
power, yielding the constant term and power relation needed for signs.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open IsLocalRing DVR Module Stacks.Chow

variable (R S : Type u) {F E : Type u}
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Field F] [Field E] [Algebra R F] [Algebra S E] [IsFractionRing R F] [IsFractionRing S E]
    [Algebra R S] [IsLocalHom (algebraMap R S)] [Algebra F E] [FiniteDimensional F E]
    [Algebra R E] [IsScalarTower R F E] [IsScalarTower R S E] [Module.Finite R S]

local notation "k" => ResidueField R
local notation "l" => ResidueField S
local notation "ι" => algebraMap F E
local notation "η" => algebraMap S E

local notation "e" => Ideal.ramificationIdx (maximalIdeal S) R
local notation "δ" => residueError R S F E

open Polynomial IntermediateField

variable [hN : Normal F E] (hp : (finrank F E).Prime)
    (hf : finrank (ResidueField R) (ResidueField S) = 1)
    {π : R} (hπ : Irreducible π) {ρ : S} (hρ : Irreducible ρ)

local notation "P" => uniformizer F hπ
local notation "Q" => uniformizer E hρ
local notation "N" => Units.map (Algebra.norm F : E →* F)

include hp hf hρ

theorem exists_uniformizer_basis : ∃ b : PowerBasis F E, b.gen = η ρ := by
  have hn : η ρ ∉ Set.range (algebraMap F E) := by
    rintro ⟨x, hx⟩
    obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible R
    have hx' : x ≠ 0 := fun h => hρ.ne_zero
      ((IsFractionRing.injective S E) (by rw [← hx, h, map_zero, map_zero]))
    let u := Units.mk0 x hx'
    have hu : N (Q) = u ^ finrank F E := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val]
      change Algebra.norm F (η ρ) = x ^ finrank F E
      rw [← hx, Algebra.norm_algebraMap]
    have hord (n : ℕ) : ord F ht (u ^ n) = n * ord F ht u := by
      induction n with
      | zero => rw [pow_zero, ← map_one (unitInField R F), ord_unit, Nat.cast_zero, zero_mul]
      | succ n ih => rw [pow_succ, ord_mul, ih, Nat.cast_succ, add_mul, one_mul]
    have he := ord_norm R S hp ht hρ (Q)
    rw [hu, hord, hf, ord_uniformizer, Nat.cast_one, one_mul] at he
    have hd := congrArg Int.natAbs he
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_one] at hd
    exact hp.ne_one (Nat.eq_one_of_dvd_one (dvd_of_mul_right_eq _ hd))
  have hg : F⟮η ρ⟯ = ⊤ := by
    rcases (isSimpleOrder_of_finrank_prime F E hp).eq_bot_or_eq_top F⟮η ρ⟯ with h | h
    · exact (hn (IntermediateField.mem_bot.mp (adjoin_simple_eq_bot_iff.mp h))).elim
    · exact h
  have hi := Algebra.IsIntegral.isIntegral (R := F) (η ρ)
  exact ⟨PowerBasis.ofAdjoinSimpleEqTop hi hg, PowerBasis.ofAdjoinSimpleEqTop_gen hi hg⟩

theorem uniformizer_minpoly_reduction :
    (minpoly R ρ).map (residue R) = X ^ finrank F E := by
  obtain ⟨b, hb⟩ := exists_uniformizer_basis R S hp hf hρ
  have hz : residue S ρ = 0 := (residue_eq_zero_iff _).mpr hρ.not_isUnit
  apply Polynomial.map_injective (algebraMap k l) (algebraMap k l).injective
  rw [residue_minpoly_eq_prod R S b hb, Polynomial.map_pow, Polynomial.map_X, hz]
  simp only [map_zero, sub_zero, Finset.prod_const, Finset.card_univ, ← pow_mul]
  rw [mul_comm, genMultiplicity_mul_card b (hN.splits _)]

include hπ

theorem uniformizer_minpoly_decomposition :
    ∃ f : R[X], minpoly R ρ = X ^ finrank F E + C π * f := by
  have hd : C π ∣ minpoly R ρ - X ^ finrank F E := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← Ideal.mem_span_singleton,
      ← (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mp hπ,
      ← residue_eq_zero_iff, ← coeff_map, Polynomial.map_sub,
      uniformizer_minpoly_reduction R S hp hf hρ, Polynomial.map_pow,
      Polynomial.map_X, sub_self, coeff_zero]
  obtain ⟨f, hf'⟩ := hd
  exact ⟨f, (sub_eq_iff_eq_add'.mp hf')⟩

theorem uniformizer_power_norm :
    ∃ f : R[X], ρ ^ finrank F E = -(algebraMap R S π * aeval ρ f) ∧
      Algebra.norm F (η ρ) = algebraMap R F ((-1) ^ finrank F E * f.coeff 0 * π) := by
  obtain ⟨f, hg⟩ := uniformizer_minpoly_decomposition R S hp hf hπ hρ
  refine ⟨f, ?_, ?_⟩
  · have he := minpoly.aeval R ρ
    rw [hg, map_add, map_pow, aeval_X, map_mul, aeval_C] at he
    exact eq_neg_of_add_eq_zero_left he
  · obtain ⟨b, hb⟩ := exists_uniformizer_basis R S hp hf hρ
    have hi := Algebra.IsIntegral.isIntegral (R := R) ρ
    have he := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly b
    rw [hb, ← b.finrank, minpoly.isIntegrallyClosed_eq_field_fractions F E hi,
      hg, coeff_map, coeff_add, coeff_X_pow, ite_eq_right hp.ne_zero.symm, zero_add,
      coeff_C_mul] at he
    rw [he]
    simp only [map_mul, map_pow, map_neg, map_one]
    rw [mul_comm (algebraMap R F π), mul_assoc]

end AlgebraicGeometry.RingMilnor.BassTate
