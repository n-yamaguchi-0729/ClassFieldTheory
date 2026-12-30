/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ClassFieldTheory.Definitions.HilbertSymbols.KummerAlgebra
public import Nyll.ClassFieldTheory.Theorems.HilbertSymbols.KummerAlgebraFiniteFree
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Localization.Away.Basic
import StacksFrontier.AlgebraicGeometry.EtaleCohomology.KummerTheory.RootExtraction

/-!
# Finite étaleness of a Kummer algebra

The quotient by `X ^ n - a` is finite étale when the exponent is invertible in
the base field.  This includes reducible polynomials: the algebra need not be
a field.
-/

@[expose] public section

namespace ClassFieldTheory

open Polynomial

universe u

/-- The canonical Kummer algebra is finite étale when its exponent is a unit
in the base field. -/
theorem kummerAlgebra_finiteEtale
    (K : Type u) [Field K] (n : ℕ+) (a : Kˣ)
    (hn : IsUnit ((n : ℕ) : K)) :
    Module.Finite K (KummerAlgebra K n a) ∧
      Algebra.Etale K (KummerAlgebra K n a) := by
  refine ⟨(kummerAlgebra_finiteFree K n a).1, ?_⟩
  change Algebra.Etale K (AdjoinRoot (X ^ (n : ℕ) - C (a : K)))
  exact Stacks.Kummer.etale_adjoinRoot_unit hn n.pos.ne' a

end ClassFieldTheory
