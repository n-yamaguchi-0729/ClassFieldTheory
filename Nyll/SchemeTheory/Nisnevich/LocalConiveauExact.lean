/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauForget

/-! # Exactness at the last stratum of the punctured germ -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {P Q T : Pair x r}

variable {D : Pair x (r + 1)}

theorem toGerm_differential [NoetherianSpace X]
    (hd : coheight x = ((r + 2 : ℕ) : ℕ∞)) (a : Layer F x r n) :
    toGerm hd F (n + 1) (differential F x r n a) = 0 := by
  obtain ⟨P, b, rfl⟩ := exists_layerClass a
  rw [differential_class, toGerm_class, pairForget_pairBoundary, map_zero]

variable [IsNoetherian X]

theorem exists_differential_class (hn : r ≤ n) (a : OpenH F D.lower n) :
    ∃ c, differential F x r n c = layerClass F D (n + 1) (relBoundary F D.le n a) := by
  obtain ⟨V, i, h, b, rfl⟩ := exists_pairForget D.small.weaken hn a
  let P : Pair x r := ⟨D.lower, V, D.small, h, i⟩
  have j : P.nextPair ≤ D := ⟨le_top, le_rfl⟩
  refine ⟨layerClass F P n b, ?_⟩
  refine (differential_class (P := P) (F := F) (n := n) b).trans ?_
  refine (layerClass_res j _).symm.trans ?_
  exact congrArg (layerClass F D (n + 1))
    ((relBoundary_res D.le P.nextPair.le j.2 j.1 (relForget F i n b)).symm.trans
      (congrArg (relBoundary F D.le n) (openRes_id _)))

theorem exists_differential_of_pairForget_eq_zero (hn : r ≤ n)
    (a : PairH F D (n + 1)) (ha : pairForget F D (n + 1) a = 0) :
    ∃ c, differential F x r n c = layerClass F D (n + 1) a := by
  obtain ⟨b, hb⟩ := (relForget_eq_zero_iff (F := F) D.le (n := n) a).mp ha
  exact (exists_differential_class (D := D) hn b).imp fun _ he =>
    he.trans (congrArg (layerClass F D (n + 1)) hb)

theorem toGerm_eq_zero_iff (hd : coheight x = ((r + 2 : ℕ) : ℕ∞)) (hn : r ≤ n)
    (a : Layer F x (r + 1) (n + 1)) :
    toGerm hd F (n + 1) a = 0 ↔ ∃ b, differential F x r n b = a := by
  constructor
  · obtain ⟨D, b, rfl⟩ := exists_layerClass a
    rw [toGerm_class_eq_zero_iff]
    rintro ⟨E, i, he⟩
    rw [← layerClass_res i]
    exact exists_differential_of_pairForget_eq_zero hn _ he
  · rintro ⟨b, rfl⟩
    exact toGerm_differential hd b

theorem ker_toGerm (hd : coheight x = ((r + 2 : ℕ) : ℕ∞))
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (hn : r ≤ n) :
    (toGerm hd F (n + 1)).ker = (differential F x r n).range :=
  AddSubgroup.ext fun _ => toGerm_eq_zero_iff hd hn _

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
