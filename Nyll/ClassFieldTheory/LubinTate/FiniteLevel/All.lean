module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.ChangedLevelCompositum
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.ChangedPrimitiveEvaluation
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.ChangedUniformizer
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.CompletedEvaluation
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.CompletedIterates
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.DivisionPolynomial
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.FiniteParameterFiltration
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.FiniteParameters
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.GaloisParameterFiltration
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.HerbrandFormula
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.HigherUnitLevelEquiv
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.LevelAbelian
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.LevelAutomorphisms
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.LevelFieldTower
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.LevelValuation
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.LocalUpperRamification
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.LowerRamification
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.LowerRamificationFormula
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.NormSubgroup
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.NormUniformizer
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.ParameterCongruence
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveAction
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveDisplacement
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveEisenstein
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveRoot
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveTorsion
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.PrimitiveUniformizer
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.StandardLocalField
public import Nyll.ClassFieldTheory.LubinTate.FiniteLevel.UpperRamification

/-!
# General finite-level Lubin--Tate theory

Public aggregate for the characteristic-independent standard division
polynomials, primitive torsion fields, analytic formal-module action, explicit
finite Galois parameterization, integral-closure valuation, ramification
filtrations and their Herbrand formula, level-field tower, and the norm of a
primitive uniformizer.  It also exports stability of a standard level under
a principal-unit change of its defining uniformizer.
-/
