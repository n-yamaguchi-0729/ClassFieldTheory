/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauGlobal
public import Nyll.SchemeTheory.Nisnevich.DivisorResidue

/-! # The first local coniveau residue is the tame residue -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {P Q T : Pair x r}

open DirectSum

open Puncture (Germ)

open RingMilnor MilnorSupport
open Puncture (germBoundary germBoundary_germ)

variable [IsIntegral X]

/-- The unique point in the stratum of codimension zero. -/
def generic (x : X) : Stratum x 0 :=
  ⟨genericPoint X, genericPoint_specializes _, Puncture.generic_coheight X⟩

theorem eq_generic (p : Stratum x 0) : p = generic x := by
  have h : p.val ≤ genericPoint X := genericPoint_specializes _
  have hm : IsMax p.val := coheight_eq_zero.mp p.property.2
  exact Subtype.ext ((genericPoint_specializes p.val).antisymm (hm h)).eq.symm

/-- Inclusion of the generic summand as the whole first term. -/
def genericEquiv (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (x : X) (n : ℕ) :
    PointH F (genericPoint X) n ≃+ Terms F x 0 n := by
  classical
  let f := fun p : Stratum x 0 => PointH F p.val n
  refine AddEquiv.ofBijective (DirectSum.of f (generic x)) ⟨?_, ?_⟩
  · intro a b h
    exact (DirectSum.of_eq_same (β := f) (generic x) a).symm.trans
      ((congrArg (fun c : Terms F x 0 n => c (generic x)) h).trans
        (DirectSum.of_eq_same (β := f) (generic x) b))
  · intro c
    refine ⟨c (generic x), DFinsupp.ext fun p => ?_⟩
    obtain rfl := eq_generic p
    exact DirectSum.of_eq_same (β := f) (generic x) _

variable [NoetherianSpace X] (hd : coheight x = ((0 + 1 : ℕ) : ℕ∞))
    [IsDiscreteValuationRing (X.presheaf.stalk x)]

theorem residue_generic_section (h : x ∈ U) (s : F.obj.obj (op (testObj (U ⊓ awayPoint x)))) :
    residue hd (generic x) F 0 (genericSection F _ (punctured_generic_mem h) s) =
      codimOneSection F x h s := by
  let b := (genericSectionEquiv F (U ⊓ awayPoint x)).symm s
  have he : closureForget F (genericPoint X) _ 0 b =
      (cohomologyZeroEquiv (testObj (U ⊓ awayPoint x)) F).symm s :=
    (cohomologyZeroEquiv _ _).eq_symm_apply.mpr
      ((genericSectionEquiv F _).apply_symm_apply s)
  refine (residue_class hd (generic x) h b).trans ?_
  change germBoundary F x 0 (Puncture.germ F x h 0
    (closureForget F (genericPoint X) _ 0 b)) = _
  rw [he, germBoundary_germ]
  rfl

theorem residue_generic (a : PointH F (genericPoint X) 0) :
    residue hd (generic x) F 0 a = codimOneBoundary F x a := by
  obtain ⟨U, h, s, rfl⟩ := exists_puncturedSection x a
  exact (residue_generic_section hd h s).trans (codimOneBoundary_section x h s).symm

omit [IsDiscreteValuationRing (X.presheaf.stalk x)] in
theorem termBoundary_generic (p : Stratum x 1)
    [IsDiscreteValuationRing (X.presheaf.stalk p.val)] (a : PointH F (genericPoint X) 0) :
    termBoundary F x 0 0 (genericEquiv F x 0 a) p = codimOneBoundary F p.val a := by
  classical
  exact (termBoundary_of_specializes (generic x) p (genericPoint_specializes _) a).trans
    (residue_generic p.property.2 a)

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
