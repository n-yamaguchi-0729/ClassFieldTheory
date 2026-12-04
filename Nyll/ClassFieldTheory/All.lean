module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ClassFieldTheory.Algebra.All
public import Nyll.ClassFieldTheory.AbstractClassFieldTheory.All
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.All
public import Nyll.ClassFieldTheory.AlgebraicFunctionFieldTheory.All
public import Nyll.ClassFieldTheory.Definitions.All
public import Nyll.ClassFieldTheory.GlobalClassFieldTheory.All
public import Nyll.ClassFieldTheory.HasseArf
public import Nyll.ClassFieldTheory.KroneckerWeber.All
public import Nyll.ClassFieldTheory.KummerTheory.All
public import Nyll.ClassFieldTheory.LocalClassFieldTheory.All
public import Nyll.ClassFieldTheory.LocalFieldTheory.All
public import Nyll.ClassFieldTheory.LubinTate.All
public import Nyll.ClassFieldTheory.RamificationTheory.All
public import Nyll.ClassFieldTheory.Theorems.All

/-!
# Class field theory

Local and global class field theory, including reciprocity laws, the class field axiom,
Hasse–Arf and Kronecker–Weber. Supporting constructions cover idèles, Kummer theory and
Lubin–Tate theory.

The function-field part supplies all-place adeles and ideles, degree-zero compactness,
ray congruence subgroups, the class field axiom, finite reciprocity with the actual
norm kernel, and continuous dense absolute reciprocity. The local-global comparison
and the existence theorem for arbitrary finite-index open subgroups remain under
development; see `FUNCTION_FIELD_PLAN.md`.
-/
