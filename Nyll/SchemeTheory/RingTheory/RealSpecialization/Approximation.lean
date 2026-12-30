/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Order.Filter.FilterProduct
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.Field

/-! # Approximation by real algebraic numbers in a fixed filter product -/

@[expose] public section

noncomputable section

open Filter Topology Polynomial

namespace RealSpecialization

/-- The field of real algebraic numbers. -/
abbrev AlgebraicReal := algebraicClosure ℚ ℝ

/-- A single filter is used for all operations and all polynomial identities. -/
abbrev along : Filter ℕ := hyperfilter ℕ

/-- Sequences of algebraic reals modulo equality in the filter. -/
abbrev Sequences := Germ along AlgebraicReal

/-- Embed algebraic reals as constant sequences. -/
def constant : AlgebraicReal →+* Sequences :=
  (Germ.coeRingHom along).comp (Pi.constRingHom ℕ _)

theorem constant_injective : Function.Injective constant := fun _ _ h => Germ.const_inj.mp h

instance : CharZero Sequences := charZero_of_injective_ringHom constant_injective

/-- Convergence of a sequence of algebraic reals to a prescribed real number. -/
def Approximates (s : Sequences) (x : ℝ) : Prop :=
  (s.map (fun a : AlgebraicReal => (a : ℝ))).Tendsto (𝓝 x)

theorem approximates_iff (s : ℕ → AlgebraicReal) (x : ℝ) :
    Approximates (Germ.ofFun s) x ↔ Tendsto (fun n => (s n : ℝ)) along (𝓝 x) := Iff.rfl

theorem approximates_constant (x : AlgebraicReal) : Approximates (constant x) x :=
  tendsto_const_nhds

theorem exists_approximation (x : ℝ) : ∃ s : Sequences, Approximates s x := by
  obtain ⟨a, _, _, ha⟩ := Real.exists_seq_rat_strictMono_tendsto x
  refine ⟨Germ.ofFun (fun n => (a n : AlgebraicReal)), ?_⟩
  rw [approximates_iff]
  have eq (n : ℕ) : ((a n : AlgebraicReal) : ℝ) = (a n : ℝ) :=
    map_ratCast (algebraMap AlgebraicReal ℝ) (a n)
  simpa only [eq] using ha.mono_left Nat.hyperfilter_le_atTop

namespace Approximates

variable {s t : Sequences} {x y : ℝ}

theorem unique (hs : Approximates s x) (ht : Approximates s y) : x = y := by
  induction s using Germ.inductionOn with
  | _ s => exact tendsto_nhds_unique ((approximates_iff s _).mp hs) ((approximates_iff s _).mp ht)

theorem ne_zero (hs : Approximates s x) (hx : x ≠ 0) : s ≠ 0 := by
  rintro rfl
  exact hx (hs.unique (approximates_constant 0))

theorem add (hs : Approximates s x) (ht : Approximates t y) :
    Approximates (s + t) (x + y) := by
  induction s, t using Germ.inductionOn₂ with
  | _ s t => exact ((approximates_iff s _).mp hs).add ((approximates_iff t _).mp ht)

theorem mul (hs : Approximates s x) (ht : Approximates t y) :
    Approximates (s * t) (x * y) := by
  induction s, t using Germ.inductionOn₂ with
  | _ s t => exact ((approximates_iff s _).mp hs).mul ((approximates_iff t _).mp ht)

theorem inv (hs : Approximates s x) (hx : x ≠ 0) : Approximates s⁻¹ x⁻¹ := by
  induction s using Germ.inductionOn with
  | _ s => exact ((approximates_iff s _).mp hs).inv₀ hx

end Approximates

end RealSpecialization
