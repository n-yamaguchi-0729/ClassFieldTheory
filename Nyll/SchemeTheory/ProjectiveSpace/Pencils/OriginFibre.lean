/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

module

public import StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.IncidenceFibre

/-!
# The distinguished fibre of an incidence family

Keep the Cartesian square, with its map to the original variety. A
description only of the points of the fibre would not suffice for proper
base change or for functoriality of the restriction map.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.GoodNeighbourhood

variable {k : Type u} [Field k] {X : Scheme.{u}} (p : X ⟶ Spec (.of k))
    (L : X.Modules) [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]

/-- The incidence family `vᵢ - tᵢ w` recovers the given common zero scheme
over the origin, including its original closed immersion into `X`. -/
theorem exists_isPullback_incidence_origin {c : ℕ} (v : Fin c → Γ(L, ⊤)) (w : Γ(L, ⊤)) :
    let I := partialIdeal _ (incidenceSection p L v w) c
    let D := partialIdeal L v c
    ∃ e : D.subscheme ⟶ I.subscheme,
      IsPullback e (D.subschemeι ≫ p) (I.subschemeι ≫ pullback.snd _ _) (origin c) ∧
      e ≫ I.subschemeι ≫ pullback.fst _ _ = D.subschemeι := by
  intro I D
  let ι := originSection p c
  have he : I.comap ι = D := comap_partialIdeal_incidenceSection_originSection p L v w c
  have hl : I ≤ D.map ι := Scheme.IdealSheafData.le_map_iff_comap_le.mpr he.le
  let e := D.subschemeMap I ι hl
  have hw : e ≫ I.subschemeι = D.subschemeι ≫ ι :=
    Scheme.IdealSheafData.subschemeMap_subschemeι _ _ _ _
  have h := isPullback_of_isClosedImmersion D.subschemeι I.subschemeι e ι hw.symm
    (by rw [I.ker_subschemeι, D.ker_subschemeι, he])
  refine ⟨e, h.flip.paste_vert (isPullback_originSection p c), ?_⟩
  rw [← Category.assoc, hw, Category.assoc, originSection_fst, Category.comp_id]

/-- The single equation in an affine pencil defines the usual zero scheme. -/
theorem partialIdeal_singleton (s : Γ(L, ⊤)) :
    partialIdeal L (fun _ : Fin 1 => s) 1 = zeroScheme X L s := by
  apply le_antisymm
  · exact iSup₂_le (fun _ _ => le_rfl)
  · exact le_iSup₂_of_le (0 : Fin 1) (by decide) le_rfl

end AlgebraicGeometry.GoodNeighbourhood
