/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion

/-! # Lifting finite lists of units near a closed subscheme

Given a closed immersion, finitely many units on the closed subscheme
lift simultaneously near any point of the ambient scheme. The comparison
on every test square will allow use with the actual pullbacks in the
small Nisnevich site. -/

public section

universe u

open CategoryTheory Opposite

namespace AlgebraicGeometry.Scheme.Nisnevich

variable {X Y Z : Scheme.{u}}

private theorem appLE_congr_hom {f g : Z ⟶ X} (h : f = g)
    (U : X.Opens) (hf : ⊤ ≤ f ⁻¹ᵁ U) (hg : ⊤ ≤ g ⁻¹ᵁ U) :
    f.appLE U ⊤ hf = g.appLE U ⊤ hg := by
  subst g
  rfl

private theorem appLE_commutes (f : Y ⟶ X) {U D : X.Opens}
    (h : ⊤ ≤ D.ι ⁻¹ᵁ U) (i : Z ⟶ D.toScheme) (p : Z ⟶ Y) (he : i ≫ D.ι = p ≫ f)
    (a : Γ(Y, ⊤)) (b : Γ(X, U))
    (hb : f.app U b = Y.presheaf.map (homOfLE le_top).op a) :
    i.appTop (D.ι.appLE U ⊤ h b) = p.appTop a := by
  have hi : ⊤ ≤ (i ≫ D.ι) ⁻¹ᵁ U := fun z _ => h (show i z ∈ (⊤ : D.toScheme.Opens) from trivial)
  have hp : ⊤ ≤ (p ≫ f) ⁻¹ᵁ U := he ▸ hi
  have h₁ : D.ι.appLE U ⊤ h ≫ i.appTop = f.app U ≫ p.appLE _ ⊤ hp :=
    (congrArg (fun m => D.ι.appLE U ⊤ h ≫ m) (Hom.app_eq_appLE i (U := ⊤))).trans <|
    (Hom.appLE_comp_appLE i D.ι U ⊤ ⊤ h le_rfl).trans
      ((appLE_congr_hom he U hi hp).trans (Hom.comp_appLE p f U ⊤ hp))
  have h₂ : Y.presheaf.map (homOfLE le_top).op ≫ p.appLE (f ⁻¹ᵁ U) ⊤ hp = p.appTop :=
    (Hom.map_appLE p (U := f ⁻¹ᵁ U) hp (homOfLE le_top).op).trans
      (Hom.appLE_eq_app p (U := ⊤))
  exact (ConcreteCategory.congr_hom h₁ b).trans
    ((congrArg (p.appLE (f ⁻¹ᵁ U) ⊤ hp) hb).trans (ConcreteCategory.congr_hom h₂ a))

private theorem isUnit_on_basicOpen (X : Scheme.{u}) {D U : X.Opens} (t : Γ(X, U))
    (hd : D ≤ X.basicOpen t) (he : ⊤ ≤ D.ι ⁻¹ᵁ U) : IsUnit (D.ι.appLE U ⊤ he t) := by
  have hi : ⊤ ≤ D.ι ⁻¹ᵁ X.basicOpen t := D.ι_preimage_self.ge.trans (D.ι.preimage_mono hd)
  have hu : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le t)).op t) :=
    X.toRingedSpace.isUnit_res_basicOpen t
  have hq : X.presheaf.map (homOfLE (X.basicOpen_le t)).op ≫
      D.ι.appLE (X.basicOpen t) ⊤ hi = D.ι.appLE U ⊤ he := Hom.map_appLE D.ι hi _
  rw [← hq]
  exact hu.map (D.ι.appLE (X.basicOpen t) ⊤ hi).hom

/-- A unit lifts near any point of the closed subscheme, with complementary
entry still a unit whenever the original pair defines a Steinberg relation. -/
theorem exists_lift_unit_complement (f : Y ⟶ X) [IsClosedImmersion f] (y : Y)
    (a : Γ(Y, ⊤)ˣ) :
    ∃ (W : X.Opens) (_ : f y ∈ W), ∀ D ≤ W, ∃ b : Γ(D.toScheme, ⊤)ˣ,
      (IsUnit (1 - (a : Γ(Y, ⊤))) → IsUnit (1 - (b : Γ(D.toScheme, ⊤)))) ∧
      ∀ {Z : Scheme.{u}} (i : Z ⟶ D.toScheme) (p : Z ⟶ Y), i ≫ D.ι = p ≫ f →
        i.appTop b = p.appTop a := by
  obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset
    (show f y ∈ (⊤ : X.Opens) from trivial)
  let r := Y.presheaf.map (homOfLE (show f ⁻¹ᵁ U ≤ ⊤ from le_top)).op
  obtain ⟨t, ht⟩ := f.app_surjective U hU (r a)
  have hyt : f y ∈ X.basicOpen t := by
    change y ∈ f ⁻¹ᵁ X.basicOpen t
    rw [Scheme.preimage_basicOpen, ht, Scheme.basicOpen_of_isUnit _ (a.isUnit.map r.hom)]
    exact hy
  obtain ⟨W, hw, hwt, hws⟩ : ∃ W : X.Opens, f y ∈ W ∧ W ≤ X.basicOpen t ∧
      (IsUnit (1 - (a : Γ(Y, ⊤))) → W ≤ X.basicOpen (1 - t)) := by
    by_cases h : IsUnit (1 - (a : Γ(Y, ⊤)))
    · refine ⟨X.basicOpen t ⊓ X.basicOpen (1 - t), ⟨hyt, ?_⟩, inf_le_left,
        fun _ => inf_le_right⟩
      change y ∈ f ⁻¹ᵁ X.basicOpen (1 - t)
      have hu : IsUnit (f.app U (1 - t)) := by
        rw [map_sub, map_one, ht, ← map_one r.hom, ← map_sub]
        exact h.map _
      rw [Scheme.preimage_basicOpen, Scheme.basicOpen_of_isUnit _ hu]
      exact hy
    · exact ⟨_, hyt, le_rfl, fun hu => (h hu).elim⟩
  refine ⟨W, hw, ?_⟩
  intro D hd
  have he : ⊤ ≤ D.ι ⁻¹ᵁ U :=
    D.ι_preimage_self.ge.trans (D.ι.preimage_mono ((hd.trans hwt).trans (X.basicOpen_le t)))
  refine ⟨(isUnit_on_basicOpen X t (hd.trans hwt) he).unit, ?_,
    fun _ _ h => appLE_commutes f he _ _ h a t ht⟩
  intro ha
  have hu := isUnit_on_basicOpen X (1 - t) (hd.trans (hws ha)) he
  rw [map_sub, map_one] at hu
  exact hu

/-- Simultaneous lifting of all entries of a symbol, with no reducedness
assumption on the closed subscheme. -/
theorem exists_unitTuple_lift (f : Y ⟶ X) [IsClosedImmersion f] {n : ℕ}
    (a : Fin n → Γ(Y, ⊤)ˣ) (x : X) :
    ∃ (D : X.Opens) (_ : x ∈ D) (b : Fin n → Γ(D.toScheme, ⊤)ˣ),
      ∀ {Z : Scheme.{u}} (i : Z ⟶ D.toScheme) (p : Z ⟶ Y), i ≫ D.ι = p ≫ f →
        Units.map i.appTop.hom.toMonoidHom ∘ b = Units.map p.appTop.hom.toMonoidHom ∘ a := by
  by_cases hx : x ∈ Set.range f
  · obtain ⟨y, rfl⟩ := hx
    obtain ⟨U, hU, hy, _⟩ := exists_isAffineOpen_mem_and_subset
      (show f y ∈ (⊤ : X.Opens) from trivial)
    let r := Y.presheaf.map (homOfLE (show f ⁻¹ᵁ U ≤ ⊤ from le_top)).op
    choose b hb using fun j => f.app_surjective U hU (r (a j))
    let t : Γ(X, U) := ∏ j, b j
    let D := X.basicOpen t
    have hu : IsUnit (f.app U t) := by
      unfold t
      rw [map_prod]
      exact IsUnit.prod_iff.mpr fun j _ => (hb j).symm ▸ (a j).isUnit.map r.hom
    have hyD : f y ∈ D := by
      change y ∈ f ⁻¹ᵁ X.basicOpen t
      rw [Scheme.preimage_basicOpen, Scheme.basicOpen_of_isUnit _ hu]
      exact hy
    have hd : ⊤ ≤ D.ι ⁻¹ᵁ D := D.ι_preimage_self.ge
    have he : ⊤ ≤ D.ι ⁻¹ᵁ U := hd.trans (Scheme.Hom.preimage_mono _ (X.basicOpen_le t))
    let q := D.ι.appLE U ⊤ he
    have hq : IsUnit (q t) := isUnit_on_basicOpen X t le_rfl he
    have hq' (j) : IsUnit (q (b j)) := by
      unfold t at hq
      rw [map_prod] at hq
      exact IsUnit.prod_iff.mp hq j (Finset.mem_univ j)
    refine ⟨D, hyD, fun j => (hq' j).unit, ?_⟩
    intro Z i p e
    funext j
    exact Units.ext (appLE_commutes f he i p e (a j) (b j) (hb j))
  · let D : X.Opens := ⟨(Set.range f)ᶜ, f.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    refine ⟨D, hx, fun _ => 1, ?_⟩
    intro Z i p e
    have : IsEmpty Z := ⟨fun z => (i z).property ⟨p z, (congrArg (fun g => g z) e).symm⟩⟩
    exact Subsingleton.elim _ _

end AlgebraicGeometry.Scheme.Nisnevich
