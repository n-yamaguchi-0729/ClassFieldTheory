/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Algebra.Field.ULift

/-! # Transport of algebraic closedness to the universe of geometric points -/

public section

universe u v

open Polynomial

/-- Lift an algebraically closed field to a possibly larger universe. -/
theorem IsAlgClosed.ulift {K : Type u} [Field K] [IsAlgClosed K] :
    IsAlgClosed (ULift.{v} K) := by
  let f := (ULift.ringEquiv : ULift.{v} K ≃+* K).toRingHom
  apply IsAlgClosed.of_exists_root
  intro p _ hp
  have hd : (p.map f).degree ≠ 0 := by
    rw [degree_map]
    exact (degree_pos_of_irreducible hp).ne'
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root (p.map f) hd
  refine ⟨ULift.up x, f.injective ?_⟩
  rw [map_zero, ← eval₂_at_apply, ← eval_map]
  exact hx
