/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureCoefficients
public import Nyll.SchemeTheory.Nisnevich.PunctureResidues

/-! # The diagonal in supported cohomology on the puncture

The kernel of forgetting supports is precisely the image of the
generic group. Its value at any branch is the codimension-one
boundary. This gives simultaneous control of all the components. -/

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

variable [IsNoetherian X] [IsNormal X] (hd : coheight x = 2)

local notation "η" => genericPoint X

/-- A representative of the boundary of a generic class. -/
def diagonalValue (a : PointH F (η) 0) : PairGerm F x 1 :=
  let e := exists_pairSection hd a
  pairClass F e.choose 1 (pairSection F e.choose e.choose_spec.choose)

theorem component_diagonalValue (p : Branch x) (a : PointH F (η) 0) :
    letI := p.dvr
    component p hd F 1 (diagonalValue hd a) = codimOneBoundary F p.val a := by
  let := p.dvr
  let e := exists_pairSection hd a
  exact (component_pairSection p hd (F := F) (P := e.choose) e.choose_spec.choose).trans
    (congrArg (codimOneBoundary F p.val) e.choose_spec.choose_spec)

/-- The simultaneous boundary on the branches of the puncture. -/
def supportDiagonal (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) :
    PointH F (η) 0 →+ PairGerm F x 1 where
  toFun := diagonalValue hd
  map_zero' := by
    apply component_ext hd
    intro p
    rw [component_diagonalValue, map_zero, map_zero]
  map_add' a b := by
    apply component_ext hd
    intro p
    rw [component_diagonalValue, map_add, map_add, component_diagonalValue,
      component_diagonalValue]

theorem component_supportDiagonal (p : Branch x) (a : PointH F (η) 0) :
    letI := p.dvr
    component p hd F 1 (supportDiagonal hd F a) = codimOneBoundary F p.val a :=
  component_diagonalValue hd p a

theorem supportDiagonal_section (s : F.obj.obj (op (testObj P.lower))) :
    supportDiagonal hd F (genericSection F P.lower P.generic s) =
      pairClass F P 1 (pairSection F P s) := by
  apply component_ext hd
  intro p
  exact (component_supportDiagonal hd p _).trans (component_pairSection p hd s).symm

theorem pairChange_diagonal (t : F ⟶ G) (a : PointH F (η) 0) :
    pairChange t x 1 (supportDiagonal hd F a) = supportDiagonal hd G (pointMap t (η) 0 a) := by
  obtain ⟨P, s, rfl⟩ := exists_pairSection hd a
  rw [genericSection_natural, supportDiagonal_section (P := P), supportDiagonal_section (P := P),
    pairChange_section]

theorem forgetPairs_supportDiagonal (a : PointH F (η) 0) :
    forgetPairs F x 1 (supportDiagonal hd F a) = 0 := by
  obtain ⟨P, s, rfl⟩ := exists_pairSection hd a
  exact (forgetPairs_eq_zero_iff hd _).mpr ⟨P, s, (supportDiagonal_section hd s).symm⟩

theorem forgetPairs_eq_zero_iff_diagonal (a : PairGerm F x 1) :
    forgetPairs F x 1 a = 0 ↔ ∃ b, supportDiagonal hd F b = a := by
  constructor
  · intro h
    obtain ⟨P, s, rfl⟩ := (forgetPairs_eq_zero_iff hd a).mp h
    exact ⟨_, supportDiagonal_section hd (P := P) s⟩
  · rintro ⟨b, rfl⟩
    exact forgetPairs_supportDiagonal hd b

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
