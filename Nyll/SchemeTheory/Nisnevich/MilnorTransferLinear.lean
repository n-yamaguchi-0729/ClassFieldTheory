/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTensorNatural
public import StacksFrontier.AlgebraicGeometry.Chow.MilnorNorm.BassTate

/-!
# Milnor symbols with entries split into linear factors

If two entries are linear factors of a common element, their difference is
a scalar. The Steinberg relation replaces such a pair by terms having one
scalar entry. This is the local calculation behind Bass–Tate generation.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open Stacks.Chow

variable (F : Type u) {E : Type u} [Field F] [Field E] [Algebra F E] (a : E) {n : ℕ}

local notation "ι" => algebraMap F E
local notation "j" => Units.map (RingHom.toMonoidHom (algebraMap F E))

/-- Nonzero scalar entries and monic linear factors evaluated at `a`. -/
def linearFactors : Set Eˣ :=
  {u | (∃ c : Fˣ, j c = u) ∨ ∃ b : F, (u : E) = a - (ι) b}

/-- Products of the nonzero linear factors and scalars. -/
def splitUnits : Submonoid Eˣ := Submonoid.closure (linearFactors F a)

theorem scalar_mem_splitUnits (c : Fˣ) : j c ∈ splitUnits F a :=
  Submonoid.subset_closure (Or.inl ⟨c, rfl⟩)

theorem factor_mem_splitUnits (u : Eˣ) (b : F) (h : (u : E) = a - (ι) b) :
    u ∈ splitUnits F a :=
  Submonoid.subset_closure (Or.inr ⟨b, h⟩)

/-- The span of symbols with first entry a product of linear factors and
the remaining entries in the ground field. -/
def linearSymbols (n : ℕ) : AddSubgroup (K E (n + 1)) :=
  AddSubgroup.closure {z | ∃ u ∈ splitUnits F a, ∃ x : K F n, prepend u (map (ι) n x) = z}

variable {F a}

theorem linearSymbols_mem {u : Eˣ} (hu : u ∈ splitUnits F a) (x : K F n) :
    prepend u (map (ι) n x) ∈ linearSymbols F a n :=
  AddSubgroup.subset_closure ⟨u, hu, x, rfl⟩

theorem prepend_pair_scalar (u v : Eˣ) (b : Fˣ) (h : (u : E) + (ι) b = (v : E))
    (z : K E n) :
    prepend u (prepend v z) = prepend u (prepend (j b) z) -
      prepend v (prepend (j b) z) - prepend v (prepend (-1) z) := by
  apply toMilnorRing_injective
  have hp := milnorKSymbol_mul_of_add_eq' (φ := u) (f := j b) (ψ := v) h
  simp only [map_sub, toMilnorRing_prepend, ← mul_assoc]
  rw [hp, sub_mul, sub_mul, milnorKNegOne_eq]

end AlgebraicGeometry.RingMilnor.BassTate
