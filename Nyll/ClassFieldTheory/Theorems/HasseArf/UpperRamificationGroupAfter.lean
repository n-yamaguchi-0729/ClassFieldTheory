module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Nyll.ClassFieldTheory.Definitions.HasseArf.IsUpperRamificationJump
public import Nyll.ClassFieldTheory.Theorems.HasseArf.UpperRamificationGroupAntitone

/-!
# The right-limit upper ramification group
-/

public section

namespace ClassFieldTheory

universe u v

/-- The right-limit upper group lies in the group at the limiting index. -/
theorem upperRamificationGroupAfter_le
    (K : Type u) (L : Type v) [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsAbelianGalois K L]
    [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L]
    [Valuation.HasExtension (ValuativeRel.valuation K) (ValuativeRel.valuation L)]
    (t : ℝ) :
    upperRamificationGroupAfter K L t ≤ upperRamificationGroup K L t := by
  apply iSup_le
  intro s
  exact upperRamificationGroup_antitone K L (le_of_lt s.property)

end ClassFieldTheory
