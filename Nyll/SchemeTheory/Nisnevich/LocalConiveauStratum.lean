/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureGeometry

/-! # The codimension filtration near a point

The opens in the filtration contain all generizations of a fixed
point of codimension strictly below a given bound. No catenarity
or equidimensionality assumption is needed for this filtration.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}

/-- Generizations of the fixed point in codimension exactly `r`. -/
abbrev Stratum (x : X) (r : ℕ) := {p : X // p ⤳ x ∧ coheight p = r}

/-- An open neighbourhood of the local stratum of codimension less than `r`. -/
def Below (x : X) (r : ℕ) (U : X.Opens) : Prop :=
  ∀ y : X, y ⤳ x → coheight y < r → y ∈ U

theorem Below.mono (h : Below x r U) (i : U ≤ V) : Below x r V :=
  fun y hy hc => i (h y hy hc)

theorem Below.inf (h : Below x r U) (k : Below x r V) : Below x r (U ⊓ V) :=
  fun y hy hc => ⟨h y hy hc, k y hy hc⟩

theorem Below.weaken (h : Below x (r + 1) U) : Below x r U :=
  fun y hy hc => h y hy (hc.trans <| Nat.cast_lt.mpr (Nat.lt_succ_self _))

theorem Below.top (x : X) (r : ℕ) : Below x r ⊤ := fun _ _ _ => trivial

theorem Below.puncture (hd : coheight x = r) (h : x ∈ U) :
    Below x r (U ⊓ awayPoint x) := by
  intro y hy hc
  refine ⟨hy.mem_open U.isOpen h, (mem_awayPoint _ _).mpr fun he => ?_⟩
  exact hc.ne ((congrArg coheight (hy.antisymm he).eq).trans hd)

theorem strict_coheight (hd : coheight x = r) (h : y ⤳ x) (ha : y ∈ awayPoint x) :
    coheight y < r := by
  have e : x < y := ⟨h, (mem_awayPoint _ _).mp ha⟩
  have m := (coheight_anti e.le).trans hd.le
  exact (coheight_strictAnti e (m.trans_lt (ENat.natCast_lt_top r))).trans_eq hd

theorem Below.exists_puncture [NoetherianSpace X] (hd : coheight x = r) (h : Below x r U) :
    ∃ V : X.Opens, x ∈ V ∧ V ⊓ awayPoint x ≤ U :=
  Puncture.exists_puncture_le x U fun y hy ha => h y hy (strict_coheight hd hy ha)

namespace Stratum

variable (p : Stratum x r)

theorem mem (h : Below x (r + 1) U) : p.val ∈ U :=
  h p.val p.property.1 (p.property.2.trans_lt <| Nat.cast_lt.mpr (Nat.lt_succ_self _))

theorem eq_of_specializes_le (h : p.val ⤳ y) (hc : coheight y ≤ r) : p.val = y := by
  by_contra he
  have e : y < p.val := ⟨h, fun e => he (h.antisymm e).eq⟩
  exact (coheight_strictAnti e (p.property.2.trans_lt (ENat.natCast_lt_top r))).not_ge
    (hc.trans p.property.2.ge)

theorem eq_of_specializes {q : Stratum x r} (h : p.val ⤳ q.val) : p = q :=
  Subtype.ext (p.eq_of_specializes_le h q.property.2.le)

theorem near (h : p.val ∈ U) : Below x (r + 1) (U ⊔ awayPoint p.val) := by
  intro y _ hc
  by_cases e : p.val ⤳ y
  · rw [Nat.cast_succ, ENat.lt_add_one_iff (ENat.natCast_ne_top r)] at hc
    exact Or.inl (p.eq_of_specializes_le e hc ▸ h)
  exact Or.inr ((mem_awayPoint _ _).mpr e)

theorem away : Below x r (awayPoint p.val) :=
  fun _ _ hc => (mem_awayPoint _ _).mpr fun e =>
    hc.not_ge (p.property.2.ge.trans (coheight_anti (show _ ≤ p.val from e)))

theorem exists_projection [NoetherianSpace X] (h : Below x r U) (k : Below x (r + 1) V) :
    ∃ W : X.Opens, p.val ∈ W ∧ W ≤ V ∧ W ⊓ awayPoint p.val ≤ U := by
  have h' : Below p.val r U := fun z hz => h z (hz.trans p.property.1)
  obtain ⟨D, hd, he⟩ := h'.exists_puncture p.property.2
  exact ⟨V ⊓ D, ⟨p.mem k, hd⟩, inf_le_left, (inf_le_inf_right _ inf_le_right).trans he⟩

end Stratum

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
