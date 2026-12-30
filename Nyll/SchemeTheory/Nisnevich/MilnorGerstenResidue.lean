/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceResidue

/-! # Height-one residue families in arbitrary weight

The first Gersten differential for a normal Noetherian domain takes
values in a direct sum. Each symbol has finite support because its
entries are units at almost all height-one primes.
-/

@[expose] public section

noncomputable section

universe u

open Stacks.Chow Filter
open scoped DirectSum

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten

variable {R : Type u} [CommRing R]

/-- The codimension-one summand of the Gersten complex in weight n + 2. -/
abbrev Residues (R : Type u) [CommRing R] (n : ℕ) :=
  ⨁ p : HeightOnePrime R, K (Kappa p) (n + 1)

open scoped Classical in
/-- Include one residue field at the corresponding height-one prime. -/
def single (p : HeightOnePrime R) (n : ℕ) : K (Kappa p) (n + 1) →+ Residues R n :=
  DirectSum.of (fun q : HeightOnePrime R => K (Kappa q) (n + 1)) p

variable {n : ℕ}

@[simp]
theorem single_apply (p : HeightOnePrime R) (x : K (Kappa p) (n + 1)) :
    single p n x p = x := by
  classical
  exact DirectSum.of_eq_same _ _

theorem single_apply_ne {p q : HeightOnePrime R} (h : p ≠ q) (x : K (Kappa p) (n + 1)) :
    single p n x q = 0 := by
  classical
  exact DirectSum.of_eq_of_ne _ _ _ h.symm

variable [IsDomain R] [IsNoetherianRing R] [IsIntegrallyClosed R]

local notation "F" => FractionRing R

attribute [local instance] dvr

/-- The tame residue at the generic point of one divisor. -/
abbrev residueAt (p : HeightOnePrime R) (n : ℕ) :
    K F (n + 2) →+ K (Kappa p) (n + 1) :=
  tameResidue (At p) F (n + 1)

theorem eventually_residueAt_symbol (a : Fin (n + 2) → Fˣ) :
    ∀ᶠ p : HeightOnePrime R in cofinite, residueAt p n (symbol a) = 0 := by
  filter_upwards [eventually_all.mpr fun i => eventually_unitInField (a i)] with p hp
  choose u hu using hp
  exact (congrArg (fun b => residueAt p n (symbol b)) (funext hu).symm).trans
    (tameResidue_units (At p) F u)

theorem finite_residueAt_support (x : K F (n + 2)) :
    {p : HeightOnePrime R | residueAt p n x ≠ 0}.Finite := by
  let H : AddSubgroup (K F (n + 2)) :=
    { carrier := {z | ∀ᶠ p : HeightOnePrime R in cofinite, residueAt p n z = 0}
      zero_mem' := by
        change ∀ᶠ p : HeightOnePrime R in cofinite, residueAt p n 0 = 0
        exact Eventually.of_forall fun p => map_zero _
      add_mem' := by
        intro a b ha hb
        change ∀ᶠ p : HeightOnePrime R in cofinite, residueAt p n (a + b) = 0
        filter_upwards [ha, hb] with p ha hb
        rw [map_add, ha, hb, add_zero]
      neg_mem' := by
        intro a ha
        change ∀ᶠ p : HeightOnePrime R in cofinite, residueAt p n (-a) = 0
        filter_upwards [ha] with p ha
        rw [map_neg, ha, neg_zero] }
  have he : QuotientAddGroup.mk' H = 0 := by
    apply hom_ext
    exact fun a => (QuotientAddGroup.eq_zero_iff _).mpr (eventually_residueAt_symbol a)
  exact (QuotientAddGroup.eq_zero_iff (N := H) x).mp (DFunLike.congr_fun he x)

/-- The first Gersten differential. -/
def residues (R : Type u) [CommRing R] [IsDomain R] [IsNoetherianRing R]
    [IsIntegrallyClosed R] (n : ℕ) : K (FractionRing R) (n + 2) →+ Residues R n where
  toFun x :=
    let s := finite_residueAt_support x
    ⟨fun p => residueAt p n x, Trunc.mk ⟨s.toFinset.val, fun _ =>
      or_iff_not_imp_right.mpr (fun h => s.mem_toFinset.mpr h)⟩⟩
  map_zero' := DFinsupp.ext fun p => map_zero (residueAt p n)
  map_add' x y := DFinsupp.ext fun p => map_add (residueAt p n) x y

@[simp]
theorem residues_apply (x : K F (n + 2)) (p : HeightOnePrime R) :
    residues R n x p = residueAt p n x := rfl

end AlgebraicGeometry.RingMilnor.Surface.Gersten
