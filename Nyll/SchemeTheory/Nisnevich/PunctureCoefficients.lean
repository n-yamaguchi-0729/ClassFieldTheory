/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureGeneration
public import Nyll.SchemeTheory.Nisnevich.PointCoefficients
public import Nyll.SchemeTheory.Nisnevich.BinaryCechCoefficients

/-! # Change of coefficients on punctured pairs

The projection of a supported class to a branch is compatible
with the change of coefficients. Branches together detect equality. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

variable [IsIntegral X] {P Q T : Pair x}

variable (t : F ⟶ G)

/-- Change of coefficients for one punctured pair. -/
def pairCoeff (P : Pair x) (n : ℕ) : PairH F P n →+ PairH G P n :=
  relMap t P.le n

theorem pairCoeff_res (i : P ≤ Q) (a : PairH F P n) :
    pairCoeff t Q n (pairRes F i n a) = pairRes G i n (pairCoeff t P n a) :=
  relMap_relRes t Q.le P.le i.2 (Pair.punctured_le i) a

/-- Change of coefficients in the direct limit over pairs. -/
def pairChange (x : X) (n : ℕ) : PairGerm F x n →+ PairGerm G x n := by
  classical
  refine AddCommGroup.DirectLimit.lift (fun P : Pair x => PairH F P n) (pairStageMap F n)
    (PairGerm G x n) (fun P => (pairClass G P n).comp (pairCoeff t P n)) ?_
  intro A B i a
  exact (congrArg (pairClass G B n) (pairCoeff_res t i a)).trans
    (pairClass_res i (pairCoeff t A n a))

theorem pairChange_class (a : PairH F P n) :
    pairChange t x n (pairClass F P n a) = pairClass G P n (pairCoeff t P n a) := by
  classical
  exact AddCommGroup.DirectLimit.lift_of (G := fun P : Pair x => PairH F P n)
    (f := pairStageMap F n) (PairGerm G x n)
    (fun P => (pairClass G P n).comp (pairCoeff t P n)) _ P a

theorem pairChange_section (s : F.obj.obj (op (testObj P.lower))) :
    pairChange t x 1 (pairClass F P 1 (pairSection F P s)) =
      pairClass G P 1 (pairSection G P (t.hom.app (op (testObj P.lower)) s)) :=
  (pairChange_class t (pairSection F P s)).trans
    (congrArg (pairClass G P 1) (relMap_relSectionBoundary t P.le s))

variable [NoetherianSpace X] (hd : coheight x = 2)

theorem component_pairChange (p : Branch x) (a : PairGerm F x n) :
    component p hd G n (pairChange t x n a) =
      pointMap t p.val n (component p hd F n a) := by
  obtain ⟨P, b, rfl⟩ := exists_pairClass hd a
  obtain ⟨U, h, i, j⟩ := p.exists_projection hd P
  rw [pairChange_class, component_class, component_class, project_apply p hd h i j,
    project_apply p hd h i j, pointMap_class]
  exact congrArg (pointClass G p.val h n)
    (relMap_relRes t (inf_le_left : U ⊓ awayPoint p.val ≤ U) P.le j i b).symm

include hd in
theorem component_ext {a b : PairGerm F x n}
    (h : ∀ p : Branch x, component p hd F n a = component p hd F n b) : a = b := by
  apply (branchEquiv hd F n).symm.injective
  apply DFinsupp.ext
  intro p
  rw [branchEquiv_symm_apply, branchEquiv_symm_apply, h]

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
