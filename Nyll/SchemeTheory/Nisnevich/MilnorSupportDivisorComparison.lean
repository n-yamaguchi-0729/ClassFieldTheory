/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.DivisorComparison
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportDivisorTest

/-! # Lifting relative symbols to the rational boundary

One may shrink the test chart to compare the rational representative
with the étale one. The pointed étale invariance of the congruence
quotient then supplies a rational representative for every class. -/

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

variable {P : X.Etale} {y : P.left}
    [IsIntegral P.left] [NoetherianSpace P.left]
    [IsDiscreteValuationRing (P.left.presheaf.stalk y)]

local notation "q" P:max t:max => modulusSymbol (I.comap (schemeMap P)) t d
local notation "rval" P:max t:max => relativeValue I P (generic_mem_awayPoint t) d

variable {x : X} [NoetherianSpace X] [IsDiscreteValuationRing (X.presheaf.stalk x)]

theorem codimOneRelative_eq_of_test (hx : x ∈ I.support) (h : x ∈ U)
    (c : PointExcision (schemeMap P) x y) (g : P ⟶ testObj U)
    (a : ClosureH (𝓖 d) x U 1) (s : (𝓖 d).obj.obj (op (openTest P (awayPoint y))))
    (hs : onClosure (𝓖 d) c g 1 a = supportSectionBoundary (𝓖 d) (openInclusion P (awayPoint y)) s)
    (b : K X.functionField d) (hb : (q P y) (pullField P d b) = (q P y) ((rval P y) s)) :
    codimOneRelative I hi x d b = pointClass (𝓖 d) x h 1 a := by
  obtain ⟨V, hv, i, t, ht⟩ :=
    exists_puncturedSection_le h ((milnorGenericRelativeEquiv I hi d).symm b)
  have hrep := (milnorGenericRelativeEquiv I hi d).eq_symm_apply.mp ht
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
  have cq : PointExcision (schemeMap Q) x z := c.shrink D hy
  rw [← hrep, ← pointClass_res hv i]
  refine codimOneRelative_eq_of_section I hi hx hv cq k _ _
    (onClosure_pull c cq g k f i a s hs) t ?_
  rw [hrep]
  exact centre_modulus_pull I (y := y) (z := z) f rfl (c.onOpens cq f) b s hb

variable [IsLocallyNoetherian X] [IsNormal X] (x)

theorem codimOneRelative_surjective (hx : x ∈ I.support) (d : ℕ) :
    Function.Surjective (codimOneRelative I hi x d) := by
  intro a
  obtain ⟨U, h, b, rfl⟩ := exists_pointClass a
  obtain ⟨P, _, _, g, y, c, s, hs⟩ := exists_divisor_boundary h b
  have hxy := c.over
  subst x
  have := dvr_of_etale (schemeMap P) y
  obtain ⟨e, he⟩ := exists_modulusSymbol_equiv I hi (schemeMap P) _ y rfl hx
    (residue_bijective_of_unique (schemeMap P) rfl c.unique) d
  obtain ⟨r, hr⟩ := e.surjective
    (modulusSymbol _ y d (relativeValue I P (generic_mem_awayPoint y) d s))
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk'_surjective _ r
  refine ⟨t, codimOneRelative_eq_of_test I hi hx h c g b s hs t ?_⟩
  exact (he t).trans hr

include hi in
theorem codimOneBoundary_relative_surjective (hx : x ∈ I.support) (d : ℕ) :
    Function.Surjective (codimOneBoundary (𝓖 d) x) := by
  intro b
  obtain ⟨a, ha⟩ := codimOneRelative_surjective I hi x hx d b
  exact ⟨(milnorGenericRelativeEquiv I hi d).symm a, ha⟩

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
