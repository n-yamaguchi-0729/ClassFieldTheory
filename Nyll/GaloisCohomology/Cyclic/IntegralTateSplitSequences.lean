module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.Induced
public import Nyll.GaloisCohomology.GroupTheory.CoinducedShiftNaturality
public import Nyll.GaloisCohomology.GroupTheory.InducedShiftNaturality

/-!
# Comparison maps for split coefficient sequences

An underlying linear splitting gives maps to and from the actual
coinduction and induction shift sequences, preserving the required end.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace IntegralGroupCohomology.Universe

variable {G : Type u} [Group G]

/-- Any linear map is equivariant after restriction to the trivial subgroup. -/
def restrictBotLinearHom {A B : Rep.{u} ℤ G} (f : A →ₗ[ℤ] B) :
    Rep.res (⊥ : Subgroup G).subtype A ⟶ Rep.res (⊥ : Subgroup G).subtype B :=
  Rep.ofHom ⟨f, fun g => by
    have hg : g = 1 := Subsingleton.elim _ _
    subst g
    rw [map_one, map_one]
    rfl⟩

/-- The underlying retraction supplies a map to the coinduced shift sequence. -/
def compareToCoindShift {S : ShortComplex (Rep.{u} ℤ G)} (hS : S.ShortExact)
    (split : (S.map (forget₂ (Rep.{u} ℤ G) (ModuleCat.{u} ℤ))).Splitting) :
    S ⟶ Rep.coindShiftSequence S.X₁ := by
  let R := (Rep.resFunctor (⊥ : Subgroup G).subtype : Rep.{u} ℤ G ⥤ Rep.{u} ℤ (⊥ : Subgroup G))
  let C : Rep.{u} ℤ (⊥ : Subgroup G) ⥤ Rep.{u} ℤ G := Rep.coindFunctor ℤ (⊥ : Subgroup G).subtype
  let retraction := restrictBotLinearHom (A := S.X₂) (B := S.X₁) split.r.hom
  have splitId : R.map S.f ≫ retraction = 𝟙 (R.obj S.X₁) := by
    apply Rep.hom_ext
    apply DFunLike.ext
    intro x
    let F := forget₂ (Rep.{u} ℤ G) (ModuleCat.{u} ℤ)
    exact congrArg (fun m : (S.map F).X₁ ⟶ (S.map F).X₁ => m x) split.f_r
  let middle := Rep.coindShiftUnit S.X₂ ≫ C.map retraction
  have triangle : S.f ≫ middle = Rep.coindShiftUnit S.X₁ := by
    change S.f ≫ Rep.coindShiftUnit S.X₂ ≫ C.map retraction = _
    erw [← Category.assoc, ← Rep.coindShiftUnit_naturality, Category.assoc]
    change _ ≫ C.map (R.map S.f) ≫ C.map retraction = _
    rw [← C.map_comp, splitId, C.map_id, Category.comp_id]
  let Q := Rep.coindShiftSequence S.X₁
  have zero : S.f ≫ middle ≫ Q.g = 0 := by
    erw [← Category.assoc, triangle]
    exact Q.zero
  have : Epi S.g := hS.epi_g
  exact ShortComplex.homMk (𝟙 _) middle (hS.exact.desc _ zero)
    ((Category.id_comp Q.f).trans triangle.symm) (hS.exact.g_desc _ zero).symm

/-- The underlying section supplies a map from the induced shift sequence. -/
def compareFromIndShift {S : ShortComplex (Rep.{u} ℤ G)} (hS : S.ShortExact)
    (split : (S.map (forget₂ (Rep.{u} ℤ G) (ModuleCat.{u} ℤ))).Splitting) :
    Rep.indShiftSequence S.X₃ ⟶ S := by
  let R := (Rep.resFunctor (⊥ : Subgroup G).subtype : Rep.{u} ℤ G ⥤ Rep.{u} ℤ (⊥ : Subgroup G))
  let I : Rep.{u} ℤ (⊥ : Subgroup G) ⥤ Rep.{u} ℤ G := Rep.indFunctor ℤ (⊥ : Subgroup G).subtype
  let sectionMap := restrictBotLinearHom (A := S.X₃) (B := S.X₂) split.s.hom
  have splitId : sectionMap ≫ R.map S.g = 𝟙 (R.obj S.X₃) := by
    apply Rep.hom_ext
    apply DFunLike.ext
    intro x
    let F := forget₂ (Rep.{u} ℤ G) (ModuleCat.{u} ℤ)
    exact congrArg (fun m : (S.map F).X₃ ⟶ (S.map F).X₃ => m x) split.s_g
  let middle := I.map sectionMap ≫ Rep.indShiftCounit S.X₂
  have triangle : middle ≫ S.g = Rep.indShiftCounit S.X₃ := by
    change (I.map sectionMap ≫ Rep.indShiftCounit S.X₂) ≫ S.g = _
    rw [Category.assoc, ← Rep.indShiftCounit_naturality]
    change I.map sectionMap ≫ I.map (R.map S.g) ≫ _ = _
    rw [← Category.assoc, ← I.map_comp, splitId, I.map_id, Category.id_comp]
  let Q := Rep.indShiftSequence S.X₃
  have zero : (Q.f ≫ middle) ≫ S.g = 0 := by
    erw [Category.assoc, triangle]
    exact Q.zero
  have : Mono S.f := hS.mono_f
  exact ShortComplex.homMk (hS.exact.lift _ zero) middle (𝟙 _)
    (hS.exact.lift_f _ zero) (triangle.trans (Category.comp_id Q.g).symm)

end IntegralGroupCohomology.Universe
