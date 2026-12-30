/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportRaw

/-! # Generic values of Milnor sections on étale test charts -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V : X.Etale}
    {G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

open RingMilnor

variable {d : ℕ}

local notation "M" => milnorSections d (underlying X)
local notation "𝓕" => absolute (symbolsFunctor d) X

variable (U) [IsIntegral U.left] {A B : U.left.Opens}

/-- Evaluate a Milnor section on an open test subscheme in its function field. -/
def value (h : genericPoint U.left ∈ A) (d : ℕ) :
    (absolute (symbolsFunctor d) X).obj.obj (op (openTest U A)) →+ K U.left.functionField d :=
  (milnorGenericEquivTest U d).toAddMonoidHom.comp
    (genericSection ((restrictSheaf U).obj (absolute (symbolsFunctor d) X)) A h)

theorem value_raw (h : genericPoint U.left ∈ A) (a : K Γ(U.left, A) d) :
    value U h d (milnorTestSection U A d a) =
      RingMilnor.map (U.left.presheaf.germ A (genericPoint U.left) h).hom d a :=
  milnorGenericEquivTest_section U h a

theorem value_res (h : genericPoint U.left ∈ A) (i : A ≤ B)
    (s : (𝓕).obj.obj (op (openTest U B))) :
    value U h d ((𝓕).obj.map (inside (U := U) i).op s) = value U (i h) d s :=
  congrArg (milnorGenericEquivTest U d)
    (genericSection_res (F := (restrictSheaf U).obj (𝓕)) h i s)

theorem value_eq_zero_iff (h : genericPoint U.left ∈ A)
    (s : (𝓕).obj.obj (op (openTest U A))) :
    value U h d s = 0 ↔ ∃ (D : U.left.Opens) (_ : genericPoint U.left ∈ D) (i : D ≤ A),
      (𝓕).obj.map (inside (U := U) i).op s = 0 := by
  let J := (restrictSheaf U).obj (𝓕)
  have e : milnorGenericEquivTest U d (genericSection J A h s) = 0 ↔
      genericSection J A h s = 0 := (milnorGenericEquivTest U d).map_eq_zero_iff
  exact e.trans (genericSection_eq_zero_iff (F := J) h s)

theorem value_eq_iff (h : genericPoint U.left ∈ A) (k : genericPoint U.left ∈ B)
    (s : (𝓕).obj.obj (op (openTest U A))) (t : (𝓕).obj.obj (op (openTest U B))) :
    value U h d s = value U k d t ↔
      ∃ (D : U.left.Opens) (_ : genericPoint U.left ∈ D) (i : D ≤ A) (j : D ≤ B),
        (𝓕).obj.map (inside (U := U) i).op s = (𝓕).obj.map (inside (U := U) j).op t := by
  constructor
  · intro he
    have hu : genericPoint U.left ∈ A ⊓ B := ⟨h, k⟩
    let i := (inf_le_left : A ⊓ B ≤ A)
    let j := (inf_le_right : A ⊓ B ≤ B)
    have hv : value U hu d ((𝓕).obj.map (inside (U := U) i).op s -
        (𝓕).obj.map (inside (U := U) j).op t) = 0 := by
      rw [map_sub, value_res, value_res, he, sub_self]
    obtain ⟨D, hd, l, hl⟩ := (value_eq_zero_iff U hu _).mp hv
    refine ⟨D, hd, l.trans i, l.trans j, ?_⟩
    rw [map_sub, sub_eq_zero] at hl
    rw [← inside_comp (U := U) l i, ← inside_comp (U := U) l j, op_comp, op_comp,
      Functor.map_comp, Functor.map_comp]
    exact hl
  · rintro ⟨D, hd, i, j, hij⟩
    rw [← value_res U hd i s, ← value_res U hd j t, hij]

variable {U}

theorem value_map_germ {Y Z : Scheme.{u}} [IsIntegral Y] [IsIntegral Z] (f : Y ⟶ Z)
    (hf : DenseRange f) {A : Y.Opens} {B : Z.Opens} (i : A ≤ f ⁻¹ᵁ B)
    (h : genericPoint Y ∈ A) (k : genericPoint Z ∈ B) (a : K Γ(Z, B) d) :
    RingMilnor.map (Y.presheaf.germ A (genericPoint Y) h).hom d
      (RingMilnor.map (f.appLE B A i).hom d a) =
    RingMilnor.map (f.denseFieldMap hf) d
      (RingMilnor.map (Z.presheaf.germ B (genericPoint Z) k).hom d a) := by
  have : IsDominant f := ⟨hf⟩
  have e := congrArg CommRingCat.Hom.hom (f.germ_functionFieldMap i k h)
  simp only [CommRingCat.hom_comp] at e
  rw [← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply, ← RingMilnor.map_comp,
    ← RingMilnor.map_comp, ← e]
  rfl

theorem value_toOpen [IsIntegral X] (U : X.Etale) [IsIntegral U.left]
    {A : U.left.Opens} {B : X.Opens} (i : A ≤ U.hom ⁻¹ᵁ B) (h : genericPoint U.left ∈ A)
    (k : genericPoint X ∈ B) (hf : DenseRange (show U.left ⟶ X from U.hom)) (a : K Γ(X, B) d) :
    value U h d ((𝓕).obj.map (toOpen U i).op (milnorOpenSection B d a)) =
      RingMilnor.map (Hom.denseFieldMap (X := X) (Y := U.left) U.hom hf) d
        (RingMilnor.map (X.presheaf.germ B (genericPoint X) k).hom d a) := by
  rw [openSection_toOpen]
  exact (value_raw U h _).trans (value_map_germ (Y := U.left) (Z := X) U.hom hf i h k a)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
