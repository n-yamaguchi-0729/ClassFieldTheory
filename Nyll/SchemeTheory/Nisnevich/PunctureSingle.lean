/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureComponent

/-! # A single branch in the direct limit

The restriction map at the generic point of a branch is an
isomorphism on the summand supported on it. Excision allows one
to work on punctured neighbourhoods throughout. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

variable [IsIntegral X] {P Q T : Pair x}

variable [NoetherianSpace X] (hd : coheight x = 2) (p : Branch x)

/-- A germ represented on the closure of one branch. -/
def singleClass (h : x ∈ U)
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    ClosureH F p.val (U ⊓ awayPoint x) n →+ PairGerm F x n :=
  pairClass F (Pair.single hd h p) n

omit [NoetherianSpace X] in
theorem singleClass_res (h : x ∈ U) (i : U ≤ V)
    (a : ClosureH F p.val (V ⊓ awayPoint x) n) :
    singleClass hd p h F n (closureRes F p.val (inf_le_inf_right _ i) n a) =
      singleClass hd p (i h) F n a :=
  pairClass_res (F := F) (P := Pair.single hd (i h) p) (Q := Pair.single hd h p)
    ⟨i, inf_le_inf_right _ (inf_le_inf_right _ i)⟩ a

theorem component_singleClass (h : x ∈ U)
    (a : ClosureH F p.val (U ⊓ awayPoint x) n) :
    component p hd F n (singleClass hd p h F n a) =
      pointClass F p.val (p.mem hd h) n a :=
  (component_class p hd (P := Pair.single hd h p) (F := F) (n := n) a).trans
    ((project_apply p hd (P := Pair.single hd h p) (F := F) (n := n)
      (p.mem hd h) le_rfl le_rfl a).trans
      (congrArg (pointClass F p.val (p.mem hd h) n) (closureRes_id a)))

theorem component_singleClass_other {q : Branch x} (e : q ≠ p) (h : x ∈ U)
    (a : ClosureH F p.val (U ⊓ awayPoint x) n) :
    component q hd F n (singleClass hd p h F n a) = 0 := by
  have hm : q.val ∈ (Pair.single hd h p).lower :=
    ⟨q.mem hd h, (mem_awayPoint _ _).mpr fun hs => e (Branch.eq_of_specializes hs).symm⟩
  exact (component_class q hd (P := Pair.single hd h p) (F := F) (n := n) a).trans
    (project_eq_zero_of_mem q hd hm a)

omit [NoetherianSpace X] [IsIntegral X] in
theorem Branch.near_cover (i : U ≤ V ⊔ awayPoint p.val) :
    U ≤ (U ⊓ V) ⊔ awayPoint p.val := by
  intro z hz
  exact (i hz).imp (fun hv => ⟨hz, hv⟩) id

theorem singleClass_eq_zero (h : x ∈ U) (a : ClosureH F p.val (U ⊓ awayPoint x) n)
    (ha : pointClass F p.val (p.mem hd h) n a = 0) :
    singleClass hd p h F n a = 0 := by
  obtain ⟨V, hv, i, e⟩ := (pointClass_eq_zero_iff (p.mem hd h) a).mp ha
  obtain ⟨W, hw, k⟩ := p.exists_near hd V hv
  let D := (U ⊓ W) ⊓ awayPoint x
  have j : D ≤ U ⊓ awayPoint x := inf_le_inf_right _ inf_le_left
  have hD : D ≤ V ⊔ awayPoint p.val := (inf_le_inf_right _ inf_le_right).trans k
  have he : closureRes F p.val j n a = 0 := by
    apply (closureRes_bijective p.val (inf_le_left : D ⊓ V ≤ D) (p.near_cover hD) F n).injective
    rw [map_zero, closureRes_comp]
    exact (closureRes_comp (inf_le_right : D ⊓ V ≤ V) i a).symm.trans
      ((congrArg (closureRes F p.val inf_le_right n) e).trans (map_zero _))
  have hy : x ∈ U ⊓ W := ⟨h, hw⟩
  exact (singleClass_res hd p hy inf_le_left a).symm.trans
    ((congrArg (singleClass hd p hy F n) he).trans (map_zero _))

omit [IsIntegral X] in
theorem exists_singleClass (c : PointH F p.val n) :
    ∃ (U : X.Opens) (h : x ∈ U) (a : ClosureH F p.val (U ⊓ awayPoint x) n),
      pointClass F p.val (p.mem hd h) n a = c := by
  obtain ⟨V, hv, a, rfl⟩ := exists_pointClass c
  obtain ⟨U, h, k⟩ := p.exists_near hd V hv
  let D := U ⊓ awayPoint x
  have hx : p.val ∈ D ⊓ V := ⟨p.mem hd h, hv⟩
  obtain ⟨b, hb⟩ := (closureRes_bijective p.val (inf_le_left : D ⊓ V ≤ D)
    (p.near_cover k) F n).surjective (closureRes F p.val inf_le_right n a)
  exact ⟨U, h, b, (pointClass_res hx inf_le_left b).symm.trans
    ((congrArg (pointClass F p.val hx n) hb).trans (pointClass_res hx inf_le_right a))⟩

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
