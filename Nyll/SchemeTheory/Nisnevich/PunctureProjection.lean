/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PuncturePairGerm

/-! # Restricting a pair to a prime divisor

At the generic point of a branch all other components of a support
can be removed. The resulting class in local cohomology is independent
of the chosen neighbourhood. -/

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

variable (p : Branch x)

/-- Restriction to a neighbourhood where only one component of the support remains. -/
def projectNear (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (P : Pair x) (i : U ≤ P.upper ⊓ awayPoint x) (j : U ⊓ awayPoint p.val ≤ P.lower) (n : ℕ) :
    PairH F P n →+ ClosureH F p.val U n :=
  relRes F inf_le_left P.le j i n

theorem projectNear_res (i : U ≤ P.upper ⊓ awayPoint x)
    (j : U ⊓ awayPoint p.val ≤ P.lower) (k : V ≤ U) (a : PairH F P n) :
    closureRes F p.val k n (projectNear p F P i j n a) =
      projectNear p F P (k.trans i) ((inf_le_inf_right _ k).trans j) n a :=
  relRes_comp (F := F) inf_le_left inf_le_left P.le (inf_le_inf_right (awayPoint p.val) k) k j i a

theorem projectNear_pairRes (l : P ≤ Q) (i : U ≤ Q.upper ⊓ awayPoint x)
    (j : U ⊓ awayPoint p.val ≤ Q.lower) (a : PairH F P n) :
    projectNear p F Q i j n (pairRes F l n a) =
      projectNear p F P (i.trans (Pair.punctured_le l)) (j.trans l.2) n a :=
  relRes_comp (F := F) inf_le_left Q.le P.le j i l.2 (Pair.punctured_le l) a

theorem projectNear_congr (h : p.val ∈ U) (i : U ≤ P.upper ⊓ awayPoint x)
    (j : U ⊓ awayPoint p.val ≤ P.lower) (k : p.val ∈ V) (r : V ≤ P.upper ⊓ awayPoint x)
    (s : V ⊓ awayPoint p.val ≤ P.lower) (a : PairH F P n) :
    pointClass F p.val h n (projectNear p F P i j n a) =
      pointClass F p.val k n (projectNear p F P r s n a) := by
  have hw : p.val ∈ U ⊓ V := ⟨h, k⟩
  rw [← pointClass_res hw (inf_le_left : U ⊓ V ≤ U),
    ← pointClass_res hw (inf_le_right : U ⊓ V ≤ V), projectNear_res, projectNear_res]

variable [NoetherianSpace X] (hd : coheight x = 2)

include hd in
theorem Branch.exists_projection (P : Pair x) :
    ∃ U : X.Opens, p.val ∈ U ∧ U ≤ P.upper ⊓ awayPoint x ∧
      U ⊓ awayPoint p.val ≤ P.lower := by
  have h : ∀ z : X, z ⤳ p.val → z ∈ awayPoint p.val → z ∈ P.lower := by
    intro z hz h'
    by_contra e
    have h₁ : p.val < z := ⟨hz, (mem_awayPoint _ _).mp h'⟩
    have h₂ : z < genericPoint X :=
      ⟨genericPoint_specializes _, fun g => e (g.mem_open P.lower.isOpen P.generic)⟩
    have hc := (add_le_add_left (coheight_add_one_le h₂) 1).trans (coheight_add_one_le h₁)
    rw [generic_coheight, zero_add, p.property.2] at hc
    exact (by decide : ¬ (1 : ℕ∞) + 1 ≤ 1) hc
  obtain ⟨V, hv, he⟩ := exists_puncture_le p.val P.lower h
  exact ⟨V ⊓ (P.upper ⊓ awayPoint x), ⟨hv, p.mem hd P.mem⟩, inf_le_right,
    (inf_le_inf_right _ inf_le_left).trans he⟩

/-- The value of a relative class in local cohomology at one branch. -/
def project (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (P : Pair x) (n : ℕ) :
    PairH F P n →+ PointH F p.val n :=
  let e := p.exists_projection hd P
  (pointClass F p.val e.choose_spec.1 n).comp
    (projectNear p F P e.choose_spec.2.1 e.choose_spec.2.2 n)

theorem project_apply (h : p.val ∈ U) (i : U ≤ P.upper ⊓ awayPoint x)
    (j : U ⊓ awayPoint p.val ≤ P.lower) (a : PairH F P n) :
    project p hd F P n a = pointClass F p.val h n (projectNear p F P i j n a) :=
  let e := p.exists_projection hd P
  projectNear_congr p e.choose_spec.1 e.choose_spec.2.1 e.choose_spec.2.2 h i j a

theorem project_res (l : P ≤ Q) (a : PairH F P n) :
    project p hd F Q n (pairRes F l n a) = project p hd F P n a := by
  obtain ⟨U, h, i, j⟩ := p.exists_projection hd Q
  rw [project_apply p hd h i j, projectNear_pairRes]
  exact (project_apply p hd h _ _ a).symm

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
