/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! # Roots of regular functions on dense open subschemes -/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {V X Y : Scheme.{u}} {U : Y.Opens} {t : Γ(Y, U)} {n : ℕ}

/-- A map lands in the indicated open and the pulled back section
has an actual root. -/
def HasSectionRoot (f : X ⟶ Y) {U : Y.Opens} (t : Γ(Y, U)) (n : ℕ) : Prop :=
  ∃ (e : ⊤ ≤ f ⁻¹ᵁ U) (a : Γ(X, ⊤)), a ^ n = f.appLE U ⊤ e t

theorem HasSectionRoot.precomp {f : X ⟶ Y} (h : HasSectionRoot f t n) (i : V ⟶ X) :
    HasSectionRoot (i ≫ f) t n := by
  obtain ⟨e, a, ha⟩ := h
  refine ⟨fun x _ => e (show i x ∈ (⊤ : X.Opens) from trivial), i.appTop a, ?_⟩
  have hi := appLE_comp_appLE i f U ⊤ (i ⁻¹ᵁ ⊤) e le_rfl
  rw [← map_pow, ha]
  rw [i.appLE_eq_app] at hi
  exact ConcreteCategory.congr_hom hi t

private theorem root_on_stalk [IsIntegral X] (j : V ⟶ X) [IsOpenImmersion j] [Nonempty V]
    {W : X.Opens} {s : Γ(X, W)} (h : HasSectionRoot j s n) (hn : 0 < n)
    (x : X) (hx : x ∈ W) [IsIntegrallyClosed (X.presheaf.stalk x)] :
    ∃ a : X.presheaf.stalk x, a ^ n = X.presheaf.germ W x hx s := by
  obtain ⟨e, a, ha⟩ := h
  let O := j ''ᵁ ⊤
  have : Nonempty W := ⟨⟨x, hx⟩⟩
  have : Nonempty O := ⟨⟨j (Classical.arbitrary V), _, trivial, rfl⟩⟩
  have hw : O ≤ W := by
    rintro _ ⟨v, hv, rfl⟩
    exact e hv
  let b := (j.appIso ⊤).inv a
  have he : b ^ n = X.presheaf.map (homOfLE hw).op s := by
    apply (j.appIso ⊤).commRingCatIsoToRingEquiv.injective
    change (j.appIso ⊤).hom (b ^ n) = (j.appIso ⊤).hom _
    rw [map_pow, show (j.appIso ⊤).hom b = a from
      ConcreteCategory.congr_hom (j.appIso ⊤).inv_hom_id a, ha, appIso_hom']
    exact (ConcreteCategory.congr_hom (j.map_appLE _ (homOfLE hw).op) s).symm
  let z := X.germToFunctionField O b
  have hz : z ^ n = algebraMap (X.presheaf.stalk x) X.functionField
      (X.presheaf.germ W x hx s) := by
    rw [Scheme.algebraMap_germ_eq_germToFunctionField]
    unfold z
    rw [← map_pow, he]
    exact X.presheaf.germ_res_apply (homOfLE hw) (genericPoint X)
      (((genericPoint_spec X).mem_open_set_iff O.isOpen).mpr (by simpa using ‹Nonempty O›)) s
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow
    (R := X.presheaf.stalk x) (x := z) hn (by rw [hz]; exact isIntegral_algebraMap)
  exact ⟨c, IsFractionRing.injective (X.presheaf.stalk x) X.functionField
    (by rw [map_pow, hc, hz])⟩

/-- A root on a dense open extends to the local ring at a normal point
where the original function is regular. -/
theorem HasSectionRoot.stalk [IsIntegral X] (j : V ⟶ X) [IsOpenImmersion j] [Nonempty V]
    (f : X ⟶ Y) (h : HasSectionRoot (j ≫ f) t n) (hn : 0 < n) (x : X)
    (hx : f x ∈ U) [IsIntegrallyClosed (X.presheaf.stalk x)] :
    ∃ a : X.presheaf.stalk x, a ^ n = f.stalkMap x (Y.presheaf.germ U (f x) hx t) := by
  rw [germ_stalkMap_apply]
  apply root_on_stalk j _ hn x hx
  obtain ⟨e, a, ha⟩ := h
  rw [comp_appLE] at ha
  exact ⟨e, a, ha⟩

end AlgebraicGeometry.Scheme.Hom
