/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauLayer

/-! # Cohomology of the punctured germ from the codimension filtration -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {P Q T : Pair x r}

variable [NoetherianSpace X] (hd : coheight x = r)

open Puncture (Germ germ germ_res germ_eq_zero_iff)

omit [NoetherianSpace X] in
theorem germ_openRes_congr (h : x ∈ V) (i : V ⊓ awayPoint x ≤ U)
    (k : x ∈ W) (j : W ⊓ awayPoint x ≤ U) (a : OpenH F U n) :
    germ F x h n (openRes F i n a) = germ F x k n (openRes F j n a) := by
  have hw : x ∈ V ⊓ W := ⟨h, k⟩
  rw [← germ_res hw (inf_le_left : V ⊓ W ≤ V),
    ← germ_res hw (inf_le_right : V ⊓ W ≤ W), openRes_comp, openRes_comp]

/-- Restriction to the punctured germ from any open containing all strict generizations. -/
def openGerm (h : Below x r U)
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    OpenH F U n →+ Germ F x n :=
  let e := h.exists_puncture hd
  (germ F x e.choose_spec.1 n).comp (openRes F e.choose_spec.2 n)

theorem openGerm_apply (h : Below x r U) (k : x ∈ V)
    (i : V ⊓ awayPoint x ≤ U) (a : OpenH F U n) :
    openGerm hd h F n a = germ F x k n (openRes F i n a) :=
  let e := h.exists_puncture hd
  germ_openRes_congr e.choose_spec.1 e.choose_spec.2 k i a

theorem openGerm_puncture (h : x ∈ U) (a : OpenH F (U ⊓ awayPoint x) n) :
    openGerm hd (Below.puncture hd h) F n a = germ F x h n a := by
  rw [openGerm_apply hd _ h le_rfl, openRes_id]

theorem openGerm_res (h : Below x r U) (i : U ≤ V) (a : OpenH F V n) :
    openGerm hd h F n (openRes F i n a) = openGerm hd (h.mono i) F n a := by
  obtain ⟨W, hw, j⟩ := h.exists_puncture hd
  rw [openGerm_apply hd h hw j, openRes_comp, openGerm_apply hd (h.mono i) hw (j.trans i)]

theorem openGerm_eq_zero_iff (h : Below x r U) (a : OpenH F U n) :
    openGerm hd h F n a = 0 ↔
      ∃ V : X.Opens, Below x r V ∧ ∃ i : V ≤ U, openRes F i n a = 0 := by
  constructor
  · intro he
    obtain ⟨W, hw, j⟩ := h.exists_puncture hd
    rw [openGerm_apply hd h hw j] at he
    obtain ⟨V, hv, i, e⟩ := (germ_eq_zero_iff hw _).mp he
    exact ⟨_, Below.puncture hd hv, _, (openRes_comp _ _ _).symm.trans e⟩
  · rintro ⟨V, k, i, e⟩
    rw [← openGerm_res hd k i, e, map_zero]

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
