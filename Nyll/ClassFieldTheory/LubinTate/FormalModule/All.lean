module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ClassFieldTheory.LubinTate.FormalModule.CoefficientEquation
public import Nyll.ClassFieldTheory.LubinTate.FormalModule.DegreeStabilization
public import Nyll.ClassFieldTheory.LubinTate.FormalModule.Intertwiner
public import Nyll.ClassFieldTheory.LubinTate.FormalModule.LinearTerm
public import Nyll.ClassFieldTheory.LubinTate.FormalModule.RecursiveCoefficient
public import Nyll.ClassFieldTheory.LubinTate.FormalModule.RecursiveCorrection
public import Nyll.ClassFieldTheory.LubinTate.FormalModule.RecursiveIntertwiner
public import Nyll.ClassFieldTheory.LubinTate.FormalModule.Reduction
public import Nyll.ClassFieldTheory.LubinTate.FormalModule.Series
public import Nyll.ClassFieldTheory.LubinTate.FormalModule.StandardFormalGroup
public import Nyll.ClassFieldTheory.LubinTate.FormalModule.StandardSeries

/-!
# Lubin--Tate formal modules

Public aggregate for the formal-series constructions used by Lubin--Tate
theory: composition, linear terms, intertwiners, coefficient equations,
reduction, the standard Lubin--Tate series, and the coefficientwise recursive
existence-and-uniqueness construction, including the resulting standard
commutative formal group and its coefficient-ring endomorphisms.
-/
