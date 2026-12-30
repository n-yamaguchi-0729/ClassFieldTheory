/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.DivisorGenericValue
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRelativeValue
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportSingularProjection

/-! # Relative Milnor boundaries at prime divisors

A class that extends to a relative Nisnevich section has zero symbol
modulo the image of the congruence subgroup of the stalk. Conversely
every such congruence germ extends on a Zariski neighbourhood. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open CategoryTheory.Sheaf.Support TopologicalSpace Order RingMilnor

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} [IsIntegral X] {U : X.Opens} {d : ℕ}
    (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support)

local notation "η" => genericPoint X
local notation "𝓖" n:max => relative (symbolsFunctor n) I

theorem relativeValue_toOpen_generic (P : X.Etale) [IsIntegral P.left] {A : P.left.Opens}
    (i : A ≤ P.hom ⁻¹ᵁ U) (h : genericPoint P.left ∈ A) (k : η ∈ U)
    (s : (𝓖 d).obj.obj (op (testObj U))) :
    relativeValue I P h d ((𝓖 d).obj.map (toOpen P i).op s) =
      pullField P d (milnorGenericRelativeEquiv I hi d (genericSection (𝓖 d) U k s)) := by
  rw [relativeValue, AddMonoidHom.comp_apply, forgetCongruence_res,
    milnorGenericRelativeEquiv_apply, genericSection_natural]
  exact value_toOpen_generic P i h k (forgetCongruence I _ d s)

variable (x : X) [IsDiscreteValuationRing (X.presheaf.stalk x)]

theorem modulusSymbol_eq_zero_of_open_section [IsLocallyNoetherian X] [IsNormal X]
    (hx : x ∈ I.support) (hn : 0 < d) (h : x ∈ U)
    (k : η ∈ U) (s : (𝓖 d).obj.obj (op (testObj U))) :
    modulusSymbol I x d
      (milnorGenericRelativeEquiv I hi d (genericSection (𝓖 d) U k s)) = 0 := by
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
  obtain ⟨e, he⟩ := exists_modulusSymbol_equiv I hi (schemeMap P) x y hy hx
    (residue_bijective_of_unique (schemeMap P) hy hu) d
  apply e.injective
  rw [map_zero, ← he]
  let i : (⊤ : P.left.Opens) ≤ P.hom ⁻¹ᵁ U := fun z _ => z.property
  have ht : toOpen P i = openInclusion P ⊤ := testObj_hom_ext _ _
  have hym : y ∈ (I.comap (schemeMap P)).support := by
    rw [IdealSheafData.support_comap]
    exact hx
  have hz := modulusSymbol_eq_zero_of_section (A := ⊤) I P y
    (generic_not_mem_comap I hi P) hym hn trivial s
  rw [← ht, relativeValue_toOpen_generic I hi P i trivial k] at hz
  exact hz

variable [NoetherianSpace X]

/-- Boundary of a rational Milnor class for the relative sheaf. -/
def codimOneRelative (d : ℕ) : K X.functionField d →+ PointH (𝓖 d) x 1 :=
  (codimOneBoundary (𝓖 d) x).comp (milnorGenericRelativeEquiv I hi d).symm.toAddMonoidHom

theorem codimOneRelative_section (h : x ∈ U)
    (s : (𝓖 d).obj.obj (op (testObj (U ⊓ awayPoint x)))) :
    codimOneRelative I hi x d (milnorGenericRelativeEquiv I hi d
      (genericSection (𝓖 d) _ (punctured_generic_mem h) s)) =
        codimOneSection (𝓖 d) x h s := by
  rw [codimOneRelative, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
    AddEquiv.symm_apply_apply, codimOneBoundary_section x h]

variable [IsLocallyNoetherian X] [IsNormal X]

theorem codimOneRelative_eq_zero_iff (hx : x ∈ I.support) (hn : 0 < d)
    (a : K X.functionField d) :
    codimOneRelative I hi x d a = 0 ↔ a ∈ stalkCongruence I x d := by
  change codimOneBoundary (𝓖 d) x ((milnorGenericRelativeEquiv I hi d).symm a) = 0 ↔ _
  rw [codimOneBoundary_eq_zero_iff]
  constructor
  · rintro ⟨U, h, k, s, hs⟩
    rw [← (milnorGenericRelativeEquiv I hi d).eq_symm_apply.mp hs,
      ← modulusSymbol_eq_zero_iff]
    exact modulusSymbol_eq_zero_of_open_section I hi x hx hn h k s
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨D, hD, b, s, hb, hs⟩ := exists_relativeOpen_germ I x a ha
    have h := (genericPoint_specializes x).mem_open D.isOpen hD
    rw [← hb, germ_comp_stalk x hD h, ← milnorGenericRelativeEquiv_section hi h s b hs]
    exact ⟨D, hD, h, s, ((milnorGenericRelativeEquiv I hi d).symm_apply_apply _).symm⟩

theorem codimOneRelative_ker (hx : x ∈ I.support) (hn : 0 < d) :
    (codimOneRelative I hi x d).ker = stalkCongruence I x d :=
  AddSubgroup.ext (codimOneRelative_eq_zero_iff I hi x hx hn)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
