/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportSingularComponent
public import Nyll.SchemeTheory.Nisnevich.HenselianEvaluation
import Nyll.SchemeTheory.Modules.Functoriality.AffinePullbackSections

/-! # Henselian evaluation of the relative sheaf without normality -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support CategoryTheory.Limits

attribute [local instance] smallNisnevichGrothendieck

open RingMilnor Order

variable {X : Scheme.{u}}

variable {R : Type u} [CommRing R] [HenselianLocalRing R]
    (I : X.IdealSheafData) {d : ℕ}

local notation "𝓖" => relative (symbolsFunctor d) I

theorem exists_congruence_of_henselian {U : X.Etale} (e : Spec (.of R) ≅ U.left)
    (hd : 0 < d) (s : (𝓖).obj.obj (op U)) :
    ∃ a : K Γ(U.left, ⊤) d, a ∈ congruence (closedSectionIdeal I U) d ∧
      fromGlobal U d a = forgetCongruence I U d s := by
  let r := (milnorCongruenceIsoRelative I hd).hom.hom
  obtain ⟨t, ht⟩ := (ConcreteCategory.bijective_of_isIso (r.app (op U))).surjective s
  obtain ⟨a, ha⟩ := (toSheafify_bijective_of_henselian e
    (milnorCongruenceSections I d)).surjective t
  refine ⟨a.val.down, a.property, ?_⟩
  rw [← forgetCongruence_class I hd U a.val.down a.property]
  exact congrArg (forgetCongruence I U d) ((congrArg (r.app (op U)) ha).trans ht)

variable (e : Spec (.of R) ≅ X)

local notation "T" => testObj (⊤ : X.Opens)
local notation "P" => Etale.mk (𝟙 X)

include e in
theorem exists_top_congruence_of_henselian (hd : 0 < d) (s : (𝓖).obj.obj (op (T))) :
    ∃ a : K Γ(X, ⊤) d, a ∈ congruence (closedSectionIdeal I (P)) d ∧
      forgetCongruence I (T) d s = milnorOpenSection ⊤ d a := by
  let j := (terminal_open X).from (P)
  let k : (T) ⟶ (P) :=
    MorphismProperty.Over.homMk (⊤ : X.Opens).ι (Category.comp_id _)
  have h : (𝓖).obj.map k.op ((𝓖).obj.map j.op s) = s := by
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
      (terminal_open X).hom_ext (k ≫ j) (𝟙 _), op_id, CategoryTheory.Functor.map_id]
    rfl
  obtain ⟨a, ha, he⟩ := exists_congruence_of_henselian I (U := P) e hd ((𝓖).obj.map j.op s)
  refine ⟨a, ha, ?_⟩
  rw [← h, forgetCongruence_res, ← he, fromGlobal_pull]
  have hk : k.left.appTop = (⊤ : X.Opens).topIso.inv := by
    change (⊤ : X.Opens).ι.appTop = _
    apply (cancel_mono (⊤ : X.Opens).topIso.hom).mp
    rw [TwoAffineOpenCover.AffineBaseChange.opens_ι_appTop_topIso_hom, Iso.inv_hom_id]
    exact X.presheaf.map_id _
  rw [hk]
  rfl

include e in
theorem henselian_global_mem_stalkCongruence [IsIntegral X]
    (hi : genericPoint X ∉ I.support) (x : X) (hd : 0 < d) (s : (𝓖).obj.obj (op (T))) :
    milnorGenericRelativeEquiv I hi d (genericSection (𝓖) ⊤ trivial s) ∈
      stalkCongruence I x d := by
  obtain ⟨a, ha, he⟩ := exists_top_congruence_of_henselian I e hd s
  have : IsClosedImmersion ((closedι I).app (P)) :=
    inferInstanceAs (IsClosedImmersion (pullback.fst (𝟙 X) I.subschemeι))
  have h := ker_appTop_le_stalk ((closedι I).app (P)) x
  change closedSectionIdeal I (P) ≤
    ((I.comap (𝟙 X)).stalkIdeal x).comap (X.presheaf.germ ⊤ x trivial).hom at h
  rw [IdealSheafData.comap_id] at h
  erw [milnorGenericRelativeEquiv_section hi trivial s a he, ← germ_comp_stalk x trivial trivial]
  exact map_mem_fractionCongruence _ _ (map_congruence_le _ _ _ h d ⟨a, ha, rfl⟩)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
