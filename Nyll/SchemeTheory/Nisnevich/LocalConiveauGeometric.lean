/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauStratum
public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormResidue
public import StacksFrontier.AlgebraicGeometry.Chow.PointClosureStalkDimension
public import StacksFrontier.AlgebraicGeometry.Chow.TameSymbolGeneral.Arrows
public import StacksFrontier.AlgebraicGeometry.Chow.KeyFormula.SymbolComparison

/-! # Geometric Milnor residue along an immediate specialization

The coefficient is the sum of the normalized branch residues followed
by field norms. We use the uniformizer-first convention, and compare it
in every degree with the point closure tame symbol of Stacks 0EAY.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}

open Stacks.Chow RingMilnor

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable {p q : X}

local notation "t" h:max => pointClosurePoint p (specializes_iff_mem_closure.mp h.1)

/-- The one-dimensional local ring attached to an immediate specialization. -/
abbrev closureStalk (h : IsImmediateSpecialization p q) :=
  (integralComponentAt p).subscheme.presheaf.stalk (t h)

theorem immediate_of_coheight (hp : coheight p = r) (hq : coheight q = ((r + 1 : ℕ) : ℕ∞))
    (e : p ⤳ q) : IsImmediateSpecialization p q := by
  refine ⟨e, ?_, fun z hpz hzq => ?_⟩
  · rintro rfl
    exact (Nat.lt_succ_self r).ne (Nat.cast_injective (hp.symm.trans hq))
  · by_cases h : z = p
    · exact Or.inl h
    right
    by_contra h'
    have l : z < p := ⟨hpz, fun e' => h (e'.antisymm hpz).eq⟩
    have u : z ∈ awayPoint q :=
      (mem_awayPoint _ _).mpr fun e' => h' (hzq.antisymm e').eq
    have c := coheight_add_one_le l
    rw [hp] at c
    have d := strict_coheight hq hzq u
    rw [Nat.cast_succ] at d
    exact d.not_ge c

theorem ringKrullDim_closure (h : IsImmediateSpecialization p q) :
    ringKrullDim (closureStalk h) = 1 :=
  ringKrullDim_pointClosureStalk_eq_one_of_isImmediateSpecialization h.1 h

variable [IsLocallyNoetherian X] (h : IsImmediateSpecialization p q)

/-- The residue from the generic point of a reduced point closure to a
codimension-one point on that closure. -/
def milnorResidue (n : ℕ) : K (X.residueField p) (n + 1) →+ K (X.residueField q) n :=
  letI := stalkAlgebraOfFunctionFieldEquiv (pointClosureFunctionFieldEquiv p) (t h)
  letI := isFractionRing_stalkAlgebraOfFunctionFieldEquiv (pointClosureFunctionFieldEquiv p) (t h)
  (RingMilnor.map (pointClosureResidueFieldEquiv p (specializes_iff_mem_closure.mp h.1)).toRingHom
    n).comp (oneDimResidue (closureStalk h) (X.residueField p) (ringKrullDim_closure h) n)

theorem milnorResidue_apply (a : K (X.residueField p) (n + 1)) :
    letI := stalkAlgebraOfFunctionFieldEquiv (pointClosureFunctionFieldEquiv p) (t h)
    letI := isFractionRing_stalkAlgebraOfFunctionFieldEquiv (pointClosureFunctionFieldEquiv p) (t h)
    milnorResidue h n a =
      RingMilnor.map
        (pointClosureResidueFieldEquiv p (specializes_iff_mem_closure.mp h.1)).toRingHom n
        (oneDimResidue (closureStalk h) (X.residueField p) (ringKrullDim_closure h) n a) := rfl

theorem tensorEquiv_milnorResidue (a : K (X.residueField p) (n + 1)) :
    tensorEquiv (X.residueField q) n (milnorResidue h n a) =
      (-1 : ℤ) ^ n • pointClosureTameSymbol milnorKNormFamily_preservesGrading p
        (specializes_iff_mem_closure.mp h.1) (ringKrullDim_closure h) n
        (tensorEquiv (X.residueField p) (n + 1) a) := by
  erw [milnorResidue_apply, tensorEquiv_map, tensorEquiv_oneDimResidue, map_zsmul]
  rfl

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
