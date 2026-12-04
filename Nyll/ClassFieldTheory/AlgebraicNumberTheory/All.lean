module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Adele.All
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.AdeleBaseChange
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.All
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.CompositumEmbedding
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.FiniteAbelianCompositum
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Galois.All
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.All
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.FinitePlaceAdicCompletionCongrEquiv
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.ClassGroup.AlgEquivTopology
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NormalClosure
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.NumberField.All
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.PowerResidueSymbols.All
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.QuadraticReciprocity
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Ramification.All
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.All
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.SUnit.All
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.SeparableClosureEmbedding
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.TensorProduct

/-!
# Algebraic number theory

Public root for the reusable global algebraic-number-theory layer used by
class field theory. It exports finite abelian composita, idèles and idèle
classes in extensions, normal-closure and splitting results, ray class groups,
S-units, and the ramification and degree results needed by global applications.
-/
