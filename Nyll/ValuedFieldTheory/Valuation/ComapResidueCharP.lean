/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import Nyll.ValuedFieldTheory.Valuation.ComapResidueCharacteristic
public import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Algebra
import Nyll.ValuedFieldTheory.Valuation.Subring.AlgebraicCoarsening

/-!
# Residue characteristic under pullback of valuations

The residue-field characteristic of a valuation subring is preserved by pullback along a
field embedding through the induced injective map on residue fields.
-/

@[expose] public section

namespace ValuationSubring

universe u v

/-- The residue characteristic of the specified valuation subring is
preserved by pullback along any field embedding. -/
theorem charP_residueField_comap
    {K : Type u} {L : Type v} [Field K] [Field L]
    (A : ValuationSubring L) (f : K →+* L) (p : ℕ)
    [CharP (IsLocalRing.ResidueField A) p] :
    CharP (IsLocalRing.ResidueField (A.comap f)) p :=
  let g := IsLocalRing.ResidueField.map (A.comapHom f)
  g.charP g.injective p

end ValuationSubring
