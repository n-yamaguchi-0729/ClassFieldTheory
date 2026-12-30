/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.DivisorChart
public import Nyll.SchemeTheory.Nisnevich.DivisorTestResidue

/-! # Comparing rational and étale representatives along a divisor

To compare a generic class with a boundary on a test, choose an open
representing the former and cut the latter back to that open. The tame
residue naturality then permits comparison on the smaller test. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open MilnorSupport

variable {X : Scheme.{u}} {U V : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {x : X}

local notation "η" => genericPoint X

variable {P : X.Etale} {y : P.left} {n : ℕ}

open RingMilnor

variable [IsIntegral X] [NoetherianSpace X] [IsDiscreteValuationRing (X.presheaf.stalk x)]

theorem exists_puncturedSection_le (h : x ∈ U) (a : PointH F (η) 0) :
    ∃ (V : X.Opens) (hv : x ∈ V) (_ : V ≤ U)
      (s : F.obj.obj (op (testObj (V ⊓ awayPoint x)))),
      genericSection F _ (punctured_generic_mem hv) s = a := by
  obtain ⟨V, hv, t, rfl⟩ := exists_puncturedSection x a
  have hw : x ∈ U ⊓ V := ⟨h, hv⟩
  exact ⟨U ⊓ V, hw, inf_le_left, _, genericSection_res (punctured_generic_mem hw)
    (inf_le_inf_right (awayPoint x) inf_le_right) t⟩

local notation "M" => absolute (symbolsFunctor (n + 1)) X

variable [IsIntegral P.left] [NoetherianSpace P.left]
    [IsDiscreteValuationRing (P.left.presheaf.stalk y)]

theorem codimOneMilnor_eq_of_test (h : x ∈ U)
    (c : PointExcision (schemeMap P) x y) (g : P ⟶ testObj U)
    (a : ClosureH (M) x U 1) (s : (M).obj.obj (op (openTest P (awayPoint y))))
    (hs : onClosure (M) c g 1 a = supportSectionBoundary (M) (openInclusion P (awayPoint y)) s)
    (b : K X.functionField (n + 1)) (hb : stalkResidue y n (pullField P (n + 1) b) =
        stalkResidue y n (value P (generic_mem_awayPoint y) (n + 1) s)) :
    codimOneMilnor x n b = pointClass (M) x h 1 a := by
  obtain ⟨V, hv, i, t, ht⟩ := exists_puncturedSection_le h ((milnorGenericEquiv X (n + 1)).symm b)
  have hrep := (milnorGenericEquiv X (n + 1)).eq_symm_apply.mp ht
  let D := (schemeMap P) ⁻¹ᵁ V
  have hy : y ∈ D := show schemeMap P y ∈ V from c.over.symm ▸ hv
  let Q := openTest P D
  let z : Q.left := ⟨y, hy⟩
  let f := openInclusion P D
  let k : Q ⟶ testObj V := toOpen P (A := D) le_rfl
  have : Nonempty Q.left := ⟨z⟩
  have : IsIntegral Q.left := isIntegral_of_isOpenImmersion D.ι
  have : NoetherianSpace Q.left := D.ι.isOpenEmbedding.isInducing.noetherianSpace
  have : IsDiscreteValuationRing (P.left.presheaf.stalk (D.ι z)) :=
    inferInstanceAs (IsDiscreteValuationRing (P.left.presheaf.stalk y))
  have : IsDiscreteValuationRing (Q.left.presheaf.stalk z) :=
    dvr_of_etale (Y := Q.left) D.ι z
  have q : PointExcision (schemeMap Q) x z := c.shrink D hy
  rw [← hrep, ← pointClass_res hv i]
  refine codimOneMilnor_eq_of_section hv q k _ _ (onClosure_pull c q g k f i a s hs) t ?_
  rw [hrep]
  exact centre_residue_pull (y := y) (z := z) f rfl (c.onOpens q f) b s hb

end AlgebraicGeometry.Scheme.Nisnevich
