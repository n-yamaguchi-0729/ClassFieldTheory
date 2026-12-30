/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureChartRelative
public import Nyll.SchemeTheory.Nisnevich.PunctureForget
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportEtaleStalk

/-! # Étale pullback on supported punctured germs

The inverse image of a punctured pair is another punctured pair
on a distinguished chart. Pulling all the pairs back at once
commutes with forgetting the supports. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

open MilnorSupport

variable {P : X.Etale} {D E L H : P.left.Opens} {y : P.left}
    {G : Sheaf P.left.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    (t : (restrictSheaf P).obj F ≅ G)

variable [IsIntegral X] [IsIntegral P.left] (c : PointExcision (schemeMap P) x y)
    {Q T : Pair x}

/-- The inverse image of a punctured pair on the distinguished chart. -/
def Pair.chart (Q : Pair x) : Pair y where
  upper := P.hom ⁻¹ᵁ Q.upper
  lower := P.hom ⁻¹ᵁ Q.lower
  mem := chart_mem c Q.mem
  generic := by
    change schemeMap P (genericPoint P.left) ∈ Q.lower
    rw [(schemeMap P).map_genericPoint_of_denseRange (denseRange_of_etale (schemeMap P))]
    exact Q.generic
  le := by
    intro z hz
    refine ⟨(Q.le hz).1, ?_⟩
    rw [← c.preimage]
    exact (Q.le hz).2

theorem Pair.chart_mono (i : Q ≤ T) : Q.chart c ≤ T.chart c :=
  ⟨fun _ h => i.1 h, fun _ h => i.2 h⟩

/-- Pullback along a distinguished chart at the level of one pair. -/
def chartPair (Q : Pair x) (n : ℕ) : PairH F Q n →+ PairH G (Q.chart c) n :=
  chartRelative t (Q.chart c).le Q.le le_rfl (chart_puncture c le_rfl) n

theorem chartPair_res (i : Q ≤ T) (a : PairH F Q n) :
    chartPair t c T n (pairRes F i n a) =
      pairRes G (Pair.chart_mono c i) n (chartPair t c Q n a) :=
  chartRelative_res t (Q.chart c).le Q.le le_rfl (chart_puncture c le_rfl)
    (T.chart c).le T.le le_rfl (chart_puncture c le_rfl)
    (Pair.chart_mono c i).2 (Pair.punctured_le (Pair.chart_mono c i)) i.2 (Pair.punctured_le i) a

/-- Pullback of a germ with support on finitely many branches. -/
def pairPull (n : ℕ) : PairGerm F x n →+ PairGerm G y n := by
  classical
  refine AddCommGroup.DirectLimit.lift (fun Q : Pair x => PairH F Q n) (pairStageMap F n)
    (PairGerm G y n) (fun Q => (pairClass G (Q.chart c) n).comp (chartPair t c Q n)) ?_
  intro Q T i a
  exact (congrArg (pairClass G (T.chart c) n) (chartPair_res t c i a)).trans
    (pairClass_res (Pair.chart_mono c i) (chartPair t c Q n a))

theorem pairPull_class (a : PairH F Q n) :
    pairPull t c n (pairClass F Q n a) = pairClass G (Q.chart c) n (chartPair t c Q n a) := by
  classical
  exact AddCommGroup.DirectLimit.lift_of (G := fun Q : Pair x => PairH F Q n)
    (f := pairStageMap F n) (PairGerm G y n)
    (fun Q => (pairClass G (Q.chart c) n).comp (chartPair t c Q n)) _ Q a

theorem pairPull_section (s : F.obj.obj (op (testObj Q.lower))) :
    pairPull t c 1 (pairClass F Q 1 (pairSection F Q s)) =
      pairClass G (Q.chart c) 1 (pairSection G (Q.chart c)
        (t.hom.hom.app (op (testObj (Q.chart c).lower)) (F.obj.map (toOpen P le_rfl).op s))) :=
  (pairPull_class t c _).trans (congrArg (pairClass G (Q.chart c) 1)
    (chartRelative_section t _ Q.le le_rfl (chart_puncture c le_rfl) s))

theorem forgetPairs_pairPull (hd : coheight x = 2) (a : PairGerm F x n) :
    forgetPairs G y n (pairPull t c n a) = germPull t c n (forgetPairs F x n a) := by
  obtain ⟨Q, b, rfl⟩ := exists_pairClass hd a
  rw [pairPull_class, forgetPairs_class, forgetPairs_class, germPull_germ]
  exact congrArg (germ G y (Q.chart c).mem n)
    (chartRelative_forget t (Q.chart c).le Q.le le_rfl (chart_puncture c le_rfl) b)

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
