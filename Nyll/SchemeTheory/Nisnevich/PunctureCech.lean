/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureComponent
public import Nyll.SchemeTheory.Nisnevich.BinaryCech

/-! # Local coordinates of a two-open Čech class

On a branch meeting the second open the supported class has
component the boundary of its generic value. A branch meeting
the first open has zero component. -/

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

open MilnorSupport

variable (k : B ≤ P.upper ⊓ awayPoint x) (w : P.upper ⊓ awayPoint x ≤ P.lower ⊔ B)

/-- A cocycle on the overlap, with its support kept in the first complement. -/
def pairCech (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) :
    F.obj.obj (op (testObj (P.lower ⊓ B))) →+ PairH F P 1 :=
  binaryCechSupport P.le k w F

theorem forgetPairs_pairCech (s : F.obj.obj (op (testObj (P.lower ⊓ B)))) :
    forgetPairs F x 1 (pairClass F P 1 (pairCech k w F s)) =
      germ F x P.mem 1 (binaryCech P.le k w F s) :=
  forgetPairs_class (pairCech k w F s)

variable (p : Branch x)

theorem projectNear_pairCech (i : U ≤ B) (j : U ⊓ awayPoint p.val ≤ P.lower)
    (s : F.obj.obj (op (testObj (P.lower ⊓ B)))) :
    projectNear p F P (i.trans k) j 1 (pairCech k w F s) =
      closureSectionBoundary F p.val U
        (F.obj.map (testMap (le_inf j (inf_le_left.trans i))).op s) := by
  let q : U ⊓ awayPoint p.val ≤ P.lower ⊓ B := le_inf j (inf_le_left.trans i)
  exact (relRes_comp (F := F) (inf_le_left : U ⊓ awayPoint p.val ≤ U)
    inf_le_right P.le q i inf_le_left k (binaryCechSupport P.le k w F s)).symm.trans
    ((congrArg (relRes F inf_le_left inf_le_right q i 1)
      (binaryCechSupport_res_right P.le k w s)).trans
      (relSectionBoundary_res inf_le_left inf_le_right q i s).symm)

variable [NoetherianSpace X] (hd : coheight x = 2)

theorem component_pairCech [IsLocallyNoetherian X] [IsNormal X]
    (hp : p.val ∈ B) (hg : genericPoint X ∈ P.lower ⊓ B)
    (s : F.obj.obj (op (testObj (P.lower ⊓ B)))) :
    letI := p.dvr
    component p hd F 1 (pairClass F P 1 (pairCech k w F s)) =
      codimOneBoundary F p.val (genericSection F (P.lower ⊓ B) hg s) := by
  let := p.dvr
  obtain ⟨D, h, _, e⟩ := p.exists_projection hd P
  have hu : p.val ∈ D ⊓ B := ⟨h, hp⟩
  have i : D ⊓ B ≤ B := inf_le_right
  have j : (D ⊓ B) ⊓ awayPoint p.val ≤ P.lower := (inf_le_inf_right _ inf_le_left).trans e
  rw [component_class, project_apply p hd hu (i.trans k) j, projectNear_pairCech k w p i j,
    ← genericSection_res (punctured_generic_mem hu) (le_inf j (inf_le_left.trans i)),
    codimOneBoundary_section p.val hu]
  rfl

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
