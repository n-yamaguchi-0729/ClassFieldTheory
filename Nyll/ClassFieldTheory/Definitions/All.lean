module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ClassFieldTheory.Definitions.ConductorsAndRayClassFields.All
public import Nyll.ClassFieldTheory.Definitions.FiniteAbelianExtension
public import Nyll.ClassFieldTheory.Definitions.FrobeniusAndHilbertClassFields.All
public import Nyll.ClassFieldTheory.Definitions.FunctionField.All
public import Nyll.ClassFieldTheory.Definitions.GlobalClassFieldTheory.All
public import Nyll.ClassFieldTheory.Definitions.HasseArf.All
public import Nyll.ClassFieldTheory.Definitions.HilbertSymbols.All
public import Nyll.ClassFieldTheory.Definitions.LocalClassFieldTheory.All
public import Nyll.ClassFieldTheory.Definitions.NormTheorems.All

/-!
# Class field theory definitions

Reader-facing vocabulary used by the headline theorem modules.  Primitive
leaves import Mathlib only; derived leaves import only the prerequisite
definition leaves.  Topic-level `All` modules and this root module are
aggregation-only. The function-field facade reuses the existing canonical
all-place idele class group and constructs its continuous finite Artin map
from the proved implementation; it does not duplicate those objects.
-/
