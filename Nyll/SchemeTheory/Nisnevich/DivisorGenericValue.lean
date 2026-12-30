/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportFieldMap
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCriterion
public import Nyll.SchemeTheory.Nisnevich.DivisorBoundary

/-! # The rational value of a section on an arbitrary test object

Restriction from a Zariski open to an étale test object gives the
usual map on the function fields. In particular a section defined
at a divisor has rational value with zero tame residue there. -/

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

theorem testObj_hom_ext {P : X.Etale} (f g : P ⟶ testObj U) : f = g :=
  (cancel_mono (testMap (le_top : U ≤ ⊤))).mp ((terminal_open X).hom_ext _ _)

open RingMilnor

variable [IsIntegral X] {d : ℕ}

local notation "M" => absolute (symbolsFunctor d) X

theorem value_toOpen_generic (P : X.Etale) [IsIntegral P.left] {A : P.left.Opens}
    (i : A ≤ P.hom ⁻¹ᵁ U) (h : genericPoint P.left ∈ A) (k : η ∈ U)
    (s : (M).obj.obj (op (testObj U))) :
    value P h d ((M).obj.map (toOpen P i).op s) =
      pullField P d (milnorGenericEquiv X d (genericSection (M) U k s)) := by
  obtain ⟨V, hv, l, a, ha⟩ := exists_milnorOpenSection k s
  let W := A ⊓ P.hom ⁻¹ᵁ V
  have hw : genericPoint P.left ∈ W :=
    ⟨h, show schemeMap P (genericPoint P.left) ∈ V from
      ((schemeMap P).map_genericPoint_of_denseRange (denseRange_of_etale _)).symm ▸ hv⟩
  have m : W ≤ A := inf_le_left
  have j : W ≤ P.hom ⁻¹ᵁ V := inf_le_right
  have he : (M).obj.map (inside (U := P) m).op ((M).obj.map (toOpen P i).op s) =
      (M).obj.map (toOpen P j).op ((M).obj.map (testMap l).op s) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← Functor.map_comp, ← op_comp, ← op_comp,
      testObj_hom_ext (inside m ≫ toOpen P i) (toOpen P j ≫ testMap l)]
  rw [← value_res P hw m, ← genericSection_res hv l s, he, ← ha, milnorGenericEquiv_section]
  exact value_toOpen P j hw hv (denseRange_of_etale (schemeMap P)) a

variable [IsLocallyNoetherian X] [IsNormal X] {n : ℕ}

local notation "L" => absolute (symbolsFunctor (n + 1)) X

theorem stalkResidue_of_section [IsDiscreteValuationRing (X.presheaf.stalk x)]
    (h : x ∈ U) (k : η ∈ U) (s : (L).obj.obj (op (testObj U))) :
    stalkResidue x n (milnorGenericEquiv X (n + 1) (genericSection (L) U k s)) = 0 := by
  let P := testObj U
  let y : P.left := ⟨x, h⟩
  have hy : schemeMap P y = x := rfl
  have : IsOpenImmersion (schemeMap P) := inferInstanceAs (IsOpenImmersion U.ι)
  have : Nonempty P.left := ⟨y⟩
  have : IsIntegral P.left := isIntegral_of_isOpenImmersion (schemeMap P)
  have : IsDiscreteValuationRing (X.presheaf.stalk (schemeMap P y)) :=
    inferInstanceAs (IsDiscreteValuationRing (X.presheaf.stalk x))
  have := dvr_of_etale (schemeMap P) y
  have hu := uniqueFieldLifts_of_open (schemeMap P) (Set.singleton_subset_iff.mpr ⟨y, hy⟩)
  have hm := map_bijective n _ (residue_bijective_of_unique (schemeMap P) hy hu)
  apply hm.injective
  let i : (⊤ : P.left.Opens) ≤ P.hom ⁻¹ᵁ U := fun z _ => z.property
  have hi : toOpen P i = openInclusion P ⊤ := testObj_hom_ext _ _
  have hz := residue_eq_zero_of_section (n := n) P y (A := ⊤) trivial s
  rw [← hi, value_toOpen_generic P i trivial k] at hz
  exact ((stalkResidue_pullback (schemeMap P) y n _).symm.trans hz).trans (map_zero _).symm

end AlgebraicGeometry.Scheme.Nisnevich
