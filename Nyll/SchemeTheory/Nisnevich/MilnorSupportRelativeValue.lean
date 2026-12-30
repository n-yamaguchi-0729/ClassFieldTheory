/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRelativeField
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRelativeGerm

/-! # The rational value of a relative Milnor section -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support CategoryTheory.Limits

attribute [local instance] smallNisnevichGrothendieck

open RingMilnor Order

variable {X : Scheme.{u}}

variable (I : X.IdealSheafData) {U V : X.Etale} {d : ℕ}

local notation "𝓕" => absolute (symbolsFunctor d) X
local notation "𝓖" => relative (symbolsFunctor d) I
local notation "ι" => kernel.ι (reduce (symbolsFunctor d) I)

variable (U) [IsIntegral U.left] {A : U.left.Opens}

/-- Rational value of a section with a modulus. -/
def relativeValue (h : genericPoint U.left ∈ A) (d : ℕ) :
    (relative (symbolsFunctor d) I).obj.obj (op (openTest U A)) →+
      K U.left.functionField d :=
  (value U h d).comp (forgetCongruence I _ d)

theorem relativeValue_res {B : U.left.Opens}
    (h : genericPoint U.left ∈ A) (i : A ≤ B) (s : (𝓖).obj.obj (op (openTest U B))) :
    relativeValue I U h d ((𝓖).obj.map (inside (U := U) i).op s) =
      relativeValue I U (i h) d s := by
  rw [relativeValue, relativeValue, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
    forgetCongruence_res, value_res]

theorem relativeValue_toOpen [IsIntegral X] {B : X.Opens} (i : A ≤ U.hom ⁻¹ᵁ B)
    (h : genericPoint U.left ∈ A) (k : genericPoint X ∈ B)
    (t : (𝓖).obj.obj (op (testObj B))) (a : K Γ(X, B) d)
    (ht : forgetCongruence I (testObj B) d t = milnorOpenSection B d a) :
    relativeValue I U h d ((𝓖).obj.map (toOpen U i).op t) =
      pullField U d (RingMilnor.map (X.presheaf.germ B (genericPoint X) k).hom d a) := by
  rw [relativeValue, AddMonoidHom.comp_apply, forgetCongruence_res, ht]
  exact value_toOpen U i h k (denseRange_of_etale (schemeMap U)) a

theorem relativeValue_onOpens [IsIntegral V.left] (f : V ⟶ U)
    {B : V.left.Opens} (i : B ≤ f.left ⁻¹ᵁ A)
    (h : genericPoint V.left ∈ B) (k : genericPoint U.left ∈ A)
    (s : (𝓖).obj.obj (op (openTest U A))) :
    relativeValue I V h d ((𝓖).obj.map (onOpens f i).op s) =
      RingMilnor.map (f.left.denseFieldMap (dense_left f)) d (relativeValue I U k d s) := by
  rw [relativeValue, AddMonoidHom.comp_apply, forgetCongruence_res]
  exact value_onOpens f i h k _

theorem relativeValue_eq {B : U.left.Opens} (h : genericPoint U.left ∈ A)
    (k : genericPoint U.left ∈ B) (s : (𝓖).obj.obj (op (openTest U A)))
    (t : (𝓖).obj.obj (op (openTest U B)))
    (he : relativeValue I U h d s = relativeValue I U k d t) :
    ∃ (D : U.left.Opens) (_ : genericPoint U.left ∈ D) (i : D ≤ A) (j : D ≤ B),
      (𝓖).obj.map (inside (U := U) i).op s = (𝓖).obj.map (inside (U := U) j).op t := by
  obtain ⟨D, hD, i, j, hij⟩ := (value_eq_iff U h k
    (forgetCongruence I _ d s) (forgetCongruence I _ d t)).mp he
  refine ⟨D, hD, i, j, forgetCongruence_injective I _ d ?_⟩
  rw [forgetCongruence_res, forgetCongruence_res, hij]

variable (x : U.left) [IsDiscreteValuationRing (U.left.presheaf.stalk x)]

theorem modulusSymbol_eq_zero_of_section [IsLocallyNoetherian X] [IsNormal X]
    (hi : genericPoint U.left ∉ (I.comap (schemeMap U)).support)
    (hx : x ∈ (I.comap (schemeMap U)).support)
    (hd : 0 < d) (h : genericPoint U.left ∈ A) (s : (𝓖).obj.obj (op U)) :
    modulusSymbol (I.comap (schemeMap U)) x d
      (relativeValue I U h d ((𝓖).obj.map (openInclusion U A).op s)) = 0 := by
  obtain ⟨V, _, f, y, hy, hs, a, hcong, ha⟩ := exists_pointed_congruence_raw I hd x s
  subst x
  have := etale_left f
  obtain ⟨e, he⟩ := exists_modulusSymbol_equiv (I.comap (schemeMap U)) hi f.left _ y rfl hx hs d
  apply e.injective
  rw [map_zero, ← he, modulusSymbol_eq_zero_iff, comap_left]
  rw [relativeValue, AddMonoidHom.comp_apply, forgetCongruence_res]
  have hval := value_pull_of_lift f h (forgetCongruence I _ d s) a ha
  erw [hval]
  have : IsClosedImmersion ((closedι I).app V) :=
    inferInstanceAs (IsClosedImmersion (pullback.fst V.hom I.subschemeι))
  rw [← germ_comp_stalk y trivial trivial]
  exact map_mem_fractionCongruence _ _
    (map_congruence_le _ _ _ (ker_appTop_le_stalk ((closedι I).app V) y) d ⟨a, hcong, rfl⟩)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
