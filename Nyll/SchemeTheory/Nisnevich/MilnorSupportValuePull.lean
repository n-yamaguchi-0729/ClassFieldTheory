/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportValue
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportNisnevichLift

/-! # Functoriality of generic Milnor classes under changes of test object -/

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

local notation "𝓕" => absolute (symbolsFunctor d) X

theorem onOpens_inside (f : V ⟶ U) {A C : V.left.Opens} {B D : U.left.Opens}
    (i : A ≤ f.left ⁻¹ᵁ B) (j : C ≤ f.left ⁻¹ᵁ D) (k : C ≤ A) (l : D ≤ B) :
    inside k ≫ onOpens f i = onOpens f j ≫ inside l := by
  apply (cancel_mono (openInclusion U B)).mp
  rw [Category.assoc, onOpens_inclusion, ← Category.assoc, inside_inclusion,
    Category.assoc, inside_inclusion, onOpens_inclusion]

variable [IsIntegral U.left] [IsIntegral V.left]

theorem dense_left (f : V ⟶ U) : DenseRange f.left := by
  have := etale_left f
  exact denseRange_of_etale f.left

theorem value_onOpens (f : V ⟶ U) {A : V.left.Opens} {B : U.left.Opens}
    (i : A ≤ f.left ⁻¹ᵁ B)
    (h : genericPoint V.left ∈ A) (k : genericPoint U.left ∈ B)
    (s : (𝓕).obj.obj (op (openTest U B))) :
    value V h d ((𝓕).obj.map (onOpens f i).op s) =
      RingMilnor.map (f.left.denseFieldMap (dense_left f)) d (value U k d s) := by
  obtain ⟨D, hD, l, a, ha⟩ := exists_milnorTestSection U k s
  let C := A ⊓ f.left ⁻¹ᵁ D
  have hC : genericPoint V.left ∈ C :=
    ⟨h, show f.left (genericPoint V.left) ∈ D from
      (f.left.map_genericPoint_of_denseRange (dense_left f)).symm ▸ hD⟩
  let j := (inf_le_right : C ≤ f.left ⁻¹ᵁ D)
  let m := (inf_le_left : C ≤ A)
  have e : (𝓕).obj.map (inside (U := U) l).op s = milnorTestSection U D d a := ha.symm
  have he : (𝓕).obj.map (inside (U := V) m).op ((𝓕).obj.map (onOpens f i).op s) =
      (𝓕).obj.map (onOpens f j).op ((𝓕).obj.map (inside (U := U) l).op s) := by
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp, ← op_comp, ← op_comp, onOpens_inside f i j m l]
  rw [← value_res V hC m, ← value_res U hD l s, he, e, testSection_onOpens]
  exact (value_raw V hC _).trans ((value_map_germ f.left (dense_left f) j hC hD a).trans
    (congrArg (RingMilnor.map (f.left.denseFieldMap (dense_left f)) d)
      (value_raw U hD a).symm))

theorem value_global (U : X.Etale) [IsIntegral U.left]
    {A : U.left.Opens} (h : genericPoint U.left ∈ A) (a : K Γ(U.left, ⊤) d) :
    value U h d ((𝓕).obj.map (openInclusion U A).op (fromGlobal U d a)) =
      RingMilnor.map (U.left.presheaf.germ ⊤ (genericPoint U.left) trivial).hom d a := by
  rw [fromGlobal_openInclusion]
  refine (value_raw U h _).trans ?_
  have e := congrArg CommRingCat.Hom.hom
    (U.left.presheaf.germ_res (homOfLE (le_top : A ≤ ⊤)) (genericPoint U.left) h)
  rw [CommRingCat.hom_comp] at e
  rw [← AddMonoidHom.comp_apply, ← RingMilnor.map_comp, e]

theorem value_pull_of_lift (f : V ⟶ U) {A : U.left.Opens} (h : genericPoint U.left ∈ A)
    (s : (𝓕).obj.obj (op U)) (a : K Γ(V.left, ⊤) d)
    (ha : fromGlobal V d a = (𝓕).obj.map f.op s) :
    RingMilnor.map (f.left.denseFieldMap (dense_left f)) d
        (value U h d ((𝓕).obj.map (openInclusion U A).op s)) =
      RingMilnor.map (V.left.presheaf.germ ⊤ (genericPoint V.left) trivial).hom d a := by
  have hk : genericPoint V.left ∈ f.left ⁻¹ᵁ A :=
    show f.left (genericPoint V.left) ∈ A from
      (f.left.map_genericPoint_of_denseRange (dense_left f)).symm ▸ h
  rw [← value_onOpens f le_rfl hk h, ← value_global V hk a, ha,
    ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp, ← op_comp, ← op_comp, onOpens_inclusion]

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
