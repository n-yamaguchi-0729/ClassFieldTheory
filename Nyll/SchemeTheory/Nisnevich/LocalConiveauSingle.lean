/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauProjection

/-! # Classes supported on the closure of a single point -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {P Q T : Pair x r}

variable [NoetherianSpace X] (p : Stratum x r)

/-- A germ represented on the closure of one point of the stratum. -/
def singleClass (h : Below x (r + 1) U)
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    ClosureH F p.val U n →+ Layer F x r n :=
  layerClass F (Pair.single h p) n

omit [NoetherianSpace X] in
theorem singleClass_res (h : Below x (r + 1) U) (i : U ≤ V)
    (a : ClosureH F p.val V n) :
    singleClass p h F n (closureRes F p.val i n a) =
      singleClass p (h.mono i) F n a :=
  layerClass_res (F := F) (P := Pair.single (h.mono i) p) (Q := Pair.single h p)
    ⟨i, inf_le_inf_right _ i⟩ a

theorem component_singleClass (h : Below x (r + 1) U)
    (a : ClosureH F p.val U n) :
    component p F n (singleClass p h F n a) =
      pointClass F p.val (p.mem h) n a :=
  (component_class p (P := Pair.single h p) (F := F) (n := n) a).trans
    ((project_apply p (P := Pair.single h p) (F := F) (n := n)
      (p.mem h) le_rfl le_rfl a).trans
      (congrArg (pointClass F p.val (p.mem h) n) (closureRes_id a)))

theorem component_singleClass_other {q : Stratum x r} (e : q ≠ p) (h : Below x (r + 1) U)
    (a : ClosureH F p.val U n) :
    component q F n (singleClass p h F n a) = 0 := by
  have hm : q.val ∈ (Pair.single h p).lower :=
    ⟨q.mem h, (mem_awayPoint _ _).mpr fun hs => e (p.eq_of_specializes hs).symm⟩
  exact (component_class q (P := Pair.single h p) (F := F) (n := n) a).trans
    (project_eq_zero_of_mem q hm a)

omit [NoetherianSpace X] in
theorem Stratum.near_cover (i : U ≤ V ⊔ awayPoint p.val) :
    U ≤ (U ⊓ V) ⊔ awayPoint p.val := by
  intro z hz
  exact (i hz).imp (fun hv => ⟨hz, hv⟩) id

omit [NoetherianSpace X] in
theorem singleClass_eq_zero (h : Below x (r + 1) U) (a : ClosureH F p.val U n)
    (ha : pointClass F p.val (p.mem h) n a = 0) :
    singleClass p h F n a = 0 := by
  obtain ⟨V, hv, i, e⟩ := (pointClass_eq_zero_iff (p.mem h) a).mp ha
  let D := U ⊓ (V ⊔ awayPoint p.val)
  have j : D ≤ U := inf_le_left
  have hD : D ≤ V ⊔ awayPoint p.val := inf_le_right
  have he : closureRes F p.val j n a = 0 := by
    apply (closureRes_bijective p.val (inf_le_left : D ⊓ V ≤ D) (p.near_cover hD) F n).injective
    rw [map_zero, closureRes_comp]
    exact (closureRes_comp (inf_le_right : D ⊓ V ≤ V) i a).symm.trans
      ((congrArg (closureRes F p.val inf_le_right n) e).trans (map_zero _))
  have hy : Below x (r + 1) D := h.inf (p.near hv)
  exact (singleClass_res p hy inf_le_left a).symm.trans
    ((congrArg (singleClass p hy F n) he).trans (map_zero _))

omit [NoetherianSpace X] in
theorem exists_singleClass (c : PointH F p.val n) :
    ∃ (U : X.Opens) (h : Below x (r + 1) U) (a : ClosureH F p.val U n),
      pointClass F p.val (p.mem h) n a = c := by
  obtain ⟨V, hv, a, rfl⟩ := exists_pointClass c
  have i : V ≤ V ⊔ awayPoint p.val := le_sup_left
  obtain ⟨b, hb⟩ := (closureRes_bijective p.val i le_rfl F n).surjective a
  exact ⟨_, p.near hv, b, (pointClass_res hv i b).symm.trans
    (congrArg (pointClass F p.val hv n) hb)⟩

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
