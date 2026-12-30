/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.Definitions.HilbertSymbols.KummerAlgebraNormSubgroup
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Kummer.SmallHilbertPairingTransport
public import Mathlib.NumberTheory.LocalField.Basic
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ShrinkTransport
public import Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.Small

/-!
# The reducible Kummer algebra at one

Even when its rank is `n`, the algebra `K[X]/(Xⁿ-1)` has surjective norm
under the local Kummer hypotheses. This is the simplest instance showing
that norm index and algebra rank are different invariants.
-/

@[expose] public section

noncomputable section

namespace ClassFieldTheory

universe u

/-- The Kummer algebra defined by `Xⁿ-1` has full unit norm image. -/
theorem kummerAlgebraNormSubgroup_one_eq_top
    (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    (n : ℕ+) (hnK : ((n : ℕ) : K) ≠ 0)
    (hmu : (primitiveRoots (n : ℕ) K).Nonempty) :
    kummerAlgebraNormSubgroup K n 1 = ⊤ := by
  have hB := localHilbertPairing_isLocalHilbertPairing K n hnK hmu
  apply top_unique
  intro b _
  have hbNorm : IsKummerNorm K n 1 b :=
    (hB.2.2.2 1 b).1 (by simp only [HilbertPairing.symbol, map_one, MonoidHom.one_apply])
  obtain ⟨y, hy⟩ := hbNorm
  exact ⟨y, Units.ext hy⟩

end ClassFieldTheory
