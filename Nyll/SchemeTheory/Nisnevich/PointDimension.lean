/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.ClosedSupports
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.JacobsonSpace

import StacksFrontier.Order.HeightCoheight

/-! # The last two levels in the dimension filtration

For a scheme of dimension at most `n+1`, supports in codimension `n`
consist of points whose closures have dimension at most one. Strict
specializations in such a support are closed. -/

@[expose] public section

noncomputable section

universe u

open TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

variable {X : Scheme.{u}} {x y : X} {n : ℕ}

/-- Points whose closure has dimension one, with the specialization
order convention of `Scheme`. -/
abbrev PointOne (X : Scheme.{u}) := {x : X // height x = 1}

theorem height_le_of_dim_codimension {m : ℕ}
    (hd : topologicalKrullDim X ≤ ((n + m : ℕ) : WithBot ℕ∞))
    (hc : n ≤ coheight x) : height x ≤ m := by
  have h : (height x : WithBot ℕ∞) + (coheight x : WithBot ℕ∞) ≤ topologicalKrullDim X := by
    rw [topologicalKrullDim, krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := X))]
    exact height_add_coheight_le_krullDim x
  have h' : height x + coheight x ≤ (n : ℕ∞) + m := by
    rw [← WithBot.coe_add] at h
    exact_mod_cast h.trans hd
  apply (ENat.add_le_add_iff_right (ENat.natCast_ne_top n)).mp
  rw [add_comm (m : ℕ∞)]
  exact (add_le_add_right hc _).trans h'

theorem isClosed_of_height_zero (h : height x = 0) : IsClosed ({x} : Set X) := by
  apply isClosed_of_closure_subset
  intro y hy
  have hxy := specializes_iff_mem_closure.mpr hy
  exact ((hxy.antisymm (height_eq_zero.mp h hxy)).eq).symm

theorem isClosed_of_top_codimension (hd : topologicalKrullDim X ≤ n)
    (hc : n ≤ coheight x) : IsClosed ({x} : Set X) := by
  apply isClosed_of_height_zero
  have h := height_le_of_dim_codimension (n := n) (m := 0)
    (by simpa only [Nat.add_zero] using hd) hc
  rw [Nat.cast_zero] at h
  exact le_antisymm h zero_le

theorem isClosed_of_strict_specialization (h : height x ≤ 1) (hxy : x ⤳ y) (hne : x ≠ y) :
    IsClosed ({y} : Set X) := by
  have hlt : y < x := ⟨hxy, fun e => hne (hxy.antisymm e).eq⟩
  have he : height y + 1 ≤ 0 + 1 := (height_add_one_le hlt).trans (h.trans (zero_add _).ge)
  exact isClosed_of_height_zero (le_antisymm
    ((ENat.add_le_add_iff_right ENat.one_ne_top).mp he) zero_le)

theorem PointOne.not_isClosed (x : PointOne X) : ¬ IsClosed ({x.val} : Set X) :=
  fun h => one_ne_zero (x.property.symm.trans (height_of_isClosed h))

theorem PointOne.specializes_iff_eq (x y : PointOne X) : x.val ⤳ y.val ↔ x = y := by
  refine ⟨fun h => ?_, fun h => h ▸ specializes_refl _⟩
  by_contra hne
  exact y.not_isClosed (isClosed_of_strict_specialization x.property.le h
    (fun e => hne (Subtype.ext e)))

end AlgebraicGeometry.Scheme.Nisnevich
