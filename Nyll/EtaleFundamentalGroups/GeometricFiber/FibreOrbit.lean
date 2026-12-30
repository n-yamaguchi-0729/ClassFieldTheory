/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ConnectedLifts
public import Mathlib.AlgebraicGeometry.Geometrically.Integral

/-! # Orbits over a geometrically integral fibre -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {Y W S : Scheme.{u}} {Ω E : Type u} [Field Ω] [Field E]
    {r : Y ⟶ W} {A : FiniteEtale Y} {B : FiniteEtale W}

/-- A motion fixing the base cover preserves the image of a lifted point in it. -/
theorem lift_comp_eq_of_fixed [IsSepClosed Ω] (d : A.left ⟶ B.left) (hc : A.hom ≫ r = d ≫ B.hom)
    (z : Spec (.of Ω) ⟶ Y) (k : π₁ᵉᵗ(z))
    (hk : ∀ v : (fiber (z ≫ r)).obj B, fundamentalGroupHom r z k • v = v)
    (a : (fiber z).obj A) :
    (fiberObjEquivHom z A a).left ≫ d = (fiberObjEquivHom z A (k • a)).left ≫ d := by
  let p : A ⟶ (pullback r).obj B :=
    MorphismProperty.Over.homMk (Limits.pullback.lift d A.hom hc.symm)
      (Limits.pullback.lift_snd _ _ _)
  have hp : p.left ≫ Limits.pullback.fst B.hom r = d := Limits.pullback.lift_fst _ _ _
  let e := pullbackFiberIso r z
  have h : (fiber z).map p a = (fiber z).map p (k • a) := by
    apply (ConcreteCategory.bijective_of_isIso (e.hom.app B)).injective
    have hn : k • ((fiber z).map p a) = (fiber z).map p (k • a) :=
      ConcreteCategory.congr_hom (k.asIso.hom.naturality p) a
    rw [← hn]
    exact ((pullbackFiberIso_hom_fundamentalGroupHom_apply r z k B
      ((fiber z).map p a)).trans (hk _)).symm
  have he (b : (fiber z).obj A) :
      (fiberObjEquivHom z A b).left ≫ d =
        (fiberObjEquivHom z ((pullback r).obj B) ((fiber z).map p b)).left ≫
          Limits.pullback.fst B.hom r := by
    rw [← fiberObjEquivHom_naturality]
    exact (congrArg (_ ≫ ·) hp.symm).trans (Category.assoc _ _ _).symm
  rw [he, he, h]

/-- If the map between covers has geometrically integral fibres, any two lifts
with the same image in the base cover lie in a single orbit over the fibre. -/
theorem exists_smul_of_fibre_eq [IsSepClosed Ω]
    (d : A.left ⟶ B.left) [GeometricallyIntegral d] (hc : A.hom ≫ r = d ≫ B.hom)
    {x : Spec (.of E) ⟶ W} {i : S ⟶ Y} {q : S ⟶ Spec (.of E)}
    (h : IsPullback i q r x) (y : Spec (.of Ω) ⟶ S)
    (a b : (fiber (y ≫ i)).obj A)
    (he : (fiberObjEquivHom (y ≫ i) A a).left ≫ d =
      (fiberObjEquivHom (y ≫ i) A b).left ≫ d) :
    ∃ g : π₁ᵉᵗ(y), fundamentalGroupHom i y g • a = b := by
  let m : Spec (.of Ω) ⟶ A.left := (fiberObjEquivHom (y ≫ i) A a).left
  let n : Spec (.of Ω) ⟶ A.left := (fiberObjEquivHom (y ≫ i) A b).left
  let β := m ≫ d
  let D := Limits.pullback d β
  let l := Limits.pullback.fst d β
  let t := Limits.pullback.snd d β
  have : IsIntegral D := GeometricallyIntegral.isIntegral_of_subsingleton t
  have hm : m ≫ A.hom = y ≫ i := Over.w _
  have hn : n ≫ A.hom = y ≫ i := Over.w _
  have ht : l ≫ d = t ≫ β := Limits.pullback.condition
  have hβ : β ≫ B.hom = y ≫ q ≫ x := by
    dsimp only [β]
    rw [Category.assoc, ← hc, ← Category.assoc, hm, Category.assoc, h.w]
  have hh : (l ≫ A.hom) ≫ r = (t ≫ y ≫ q) ≫ x := by
    rw [Category.assoc, hc, ← Category.assoc, ht, Category.assoc, hβ,
      Category.assoc t, Category.assoc y]
  let s := h.lift (l ≫ A.hom) (t ≫ y ≫ q) hh
  have hi : s ≫ i = l ≫ A.hom := h.lift_fst _ _ _
  have hq : s ≫ q = t ≫ y ≫ q := h.lift_snd _ _ _
  let u := Limits.pullback.lift m (𝟙 _) (Category.id_comp β).symm
  let v := Limits.pullback.lift n (𝟙 _) (he.symm.trans (Category.id_comp β).symm)
  have hu : u ≫ l = m := Limits.pullback.lift_fst _ _ _
  have hv : v ≫ l = n := Limits.pullback.lift_fst _ _ _
  have hw (w : Spec (.of Ω) ⟶ D) (hw₁ : (w ≫ l) ≫ A.hom = y ≫ i)
      (hw₂ : w ≫ t = 𝟙 _) : w ≫ s = y := by
    apply h.hom_ext
    · rw [Category.assoc, hi, ← Category.assoc, hw₁]
    · rw [Category.assoc, hq, ← Category.assoc, hw₂, Category.id_comp]
  exact exists_smul_pullback_of_connected_lifts i y A a b s l hi.symm u v
    (hw u (by rw [hu, hm]) (Limits.pullback.lift_snd _ _ _))
    (hw v (by rw [hv, hn]) (Limits.pullback.lift_snd _ _ _)) hu hv

end AlgebraicGeometry.FiniteEtale
