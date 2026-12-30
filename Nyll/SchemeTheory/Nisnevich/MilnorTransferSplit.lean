/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorTransferLinear
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.RingTheory.PowerBasis

/-!
# Splitting low-degree polynomials to generate the multiplicative group
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open Stacks.Chow

variable (F : Type u) {E : Type u} [Field F] [Field E] [Algebra F E] (a : E) {n : ℕ}

local notation "ι" => algebraMap F E
local notation "j" => Units.map (RingHom.toMonoidHom (algebraMap F E))

open Polynomial

theorem mem_splitUnits_of_aeval {f : F[X]} (hf : f.Splits) {u : Eˣ} (h : (u : E) = aeval a f) :
    u ∈ splitUnits F a := by
  induction hf using Submonoid.closure_induction generalizing u with
  | mem f hf =>
    rcases hf with ⟨c, rfl⟩ | ⟨c, rfl⟩
    · rw [aeval_C] at h
      have hc : c ≠ 0 := fun he => u.ne_zero (h.trans (he ▸ map_zero (ι)))
      have e : j (Units.mk0 c hc) = u := Units.ext h.symm
      exact e ▸ scalar_mem_splitUnits F a (Units.mk0 c hc)
    · apply factor_mem_splitUnits F a u (-c)
      rw [map_neg, sub_neg_eq_add]
      rwa [map_add, aeval_X, aeval_C] at h
  | one =>
    have hu : u = 1 := Units.ext (h.trans (map_one _))
    rw [hu]
    exact one_mem _
  | mul f g _ _ ihf ihg =>
    rw [map_mul] at h
    have hn := mul_ne_zero_iff.mp (h ▸ u.ne_zero)
    let x := Units.mk0 _ hn.1
    let y := Units.mk0 _ hn.2
    have e : u = x * y := Units.ext h
    rw [e]
    exact mul_mem (ihf rfl) (ihg rfl)

theorem splitUnits_eq_top (b : PowerBasis F E)
    (hs : ∀ f : F[X], f.natDegree < b.dim → f.Splits) : splitUnits F b.gen = ⊤ := by
  apply top_unique
  intro u _
  obtain ⟨f, hf, hu⟩ := b.exists_eq_aeval (u : E)
  exact mem_splitUnits_of_aeval F b.gen (hs f hf) hu

theorem splitUnits_eq_top_of_dim_le_two (b : PowerBasis F E) (hb : b.dim ≤ 2) :
    splitUnits F b.gen = ⊤ :=
  splitUnits_eq_top F b fun _ hf => Splits.of_natDegree_le_one (Nat.le_of_lt_succ (hf.trans_le hb))

end AlgebraicGeometry.RingMilnor.BassTate
