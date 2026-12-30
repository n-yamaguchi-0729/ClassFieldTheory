/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.WildMonodromy
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CycleMap
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianGenericPoint

/-! # Functoriality of the relative tame abelian group for quasi-finite maps -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {X Y R : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (f : X ⟶ Y) [LocallyOfFiniteType f] [LocallyQuasiFinite f] [QuasiCompact f]
    (g : Y ⟶ R) (hR : HasNumberModel R)
    {L Ω : Type u} [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of L) ⟶ X) (y : Spec (.of Ω) ⟶ Y)

local notation "u₀" => MonoidHom.toAdditive
  (ContinuousMonoidHom.toMonoidHom (abelianFundamentalGroupHom x f y))
local notation "H" => wildMonodromy p (f ≫ g) x
local notation "K" => wildMonodromy q g y

include hR in
/-- Take the normalization of the closure of each image first. Its
principal units contain the local norm images even if f is not finite. -/
theorem wildMonodromy_le_comap :
    H ≤ (K).comap u₀ := by
  have hx := p.arithmetic_jacobson
  have hy := q.arithmetic_jacobson
  have : T2Space (Additive (TopologicalAbelianization π₁ᵉᵗ(y))) :=
    inferInstanceAs (T2Space (TopologicalAbelianization π₁ᵉᵗ(y)))
  have hu : Continuous u₀ := (abelianFundamentalGroupHom x f y).continuous
  rw [wildMonodromy_eq]
  refine AddSubgroup.topologicalClosure_minimal _ ?_
    ((isClosed_wildMonodromy q g y).preimage hu)
  rw [AddSubgroup.map_le_iff_le_comap, relativeWild_le_iff]
  intro C a ha
  obtain ⟨D, j, _, _, he⟩ := exists_normalized_closure C.model q (C.inclusion ≫ f)
  have := D.model.jacobson
  let r := C.model.push D.model j
  have he' : j ≫ D.inclusion ≫ g = C.inclusion ≫ f ≫ g := by
    rw [← Category.assoc, he, Category.assoc]
  have hn : r a ∈ D.model.principal (D.inclusion ≫ g) := by
    apply C.model.principal_le_comap_push D.model j hR
    rwa [he']
  have eq : ((reciprocity q y).comp (mapClasses p q f)).comp (fromCurve p C) =
      ((reciprocity q y).comp (fromCurve q D)).comp r := by
    apply C.model.continuous_hom_ext
      (((continuous_reciprocity q y).comp (continuous_mapClasses p q f)).comp
        (continuous_fromCurve p C))
      (((continuous_reciprocity q y).comp (continuous_fromCurve q D)).comp
        (C.model.continuous_push D.model j))
    intro d
    have hpush {b c : C.normalized ⟶ Y} [LocallyOfFiniteType b] [LocallyOfFiniteType c]
        (h : b = c) : ZeroCycle.push b = ZeroCycle.push c := by subst c; rfl
    simp only [AddMonoidHom.comp_apply, r, CurveModel.push_cycles, fromCurve_cycles,
      mapClasses_cycles]
    have ht : (ZeroCycle.push f).comp (ZeroCycle.push C.inclusion) =
        (ZeroCycle.push D.inclusion).comp (ZeroCycle.push j) := by
      rw [← ZeroCycle.push_comp, ← ZeroCycle.push_comp, hpush he]
    exact congrArg (fun b => reciprocity q y (cycles q b)) (DFunLike.congr_fun ht d)
  have hm : u₀ (reciprocity p x (fromCurve p C a)) =
      reciprocity q y (fromCurve q D (r a)) :=
    (congrArg Additive.ofMul (reciprocity_mapClasses p q f x y _)).trans
      (DFunLike.congr_fun eq a)
  change u₀ (reciprocity p x (fromCurve p C a)) ∈ K
  rw [hm, wildMonodromy_eq]
  exact AddSubgroup.le_topologicalClosure _
    ⟨_, fromCurve_mem_relativeWild q g D hn, rfl⟩

/-- Induced map on the relative tame quotients of the two actual
abelianized fundamental groups. -/
def relativeAbelianMap (hR : HasNumberModel R) :
    RelativeAbelian p (f ≫ g) x →+ RelativeAbelian q g y :=
  QuotientAddGroup.map H K u₀ (wildMonodromy_le_comap p q f g hR x y)

include hR in
@[simp]
theorem relativeAbelianMap_mk (a : Additive (TopologicalAbelianization π₁ᵉᵗ(x))) :
    relativeAbelianMap p q f g x y hR (QuotientAddGroup.mk a) =
      QuotientAddGroup.mk (u₀ a) := rfl

include hR in
theorem continuous_relativeAbelianMap :
    Continuous (relativeAbelianMap p q f g x y hR) :=
  continuous_coinduced_dom.2
    (QuotientAddGroup.continuous_mk.comp (abelianFundamentalGroupHom x f y).continuous)

include hR in
theorem surjective_relativeAbelianMap [IsNormal Y] [IsOpenImmersion f] :
    Function.Surjective (relativeAbelianMap p q f g x y hR) := by
  have := IsNormalIntegral.of_stalks Y (IsNormal.stalk_normal (X := Y))
  have := f.isDominant_of_isOpenImmersion
  intro b
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective K b
  obtain ⟨t, ht⟩ := abelianFundamentalGroupHom_surjective_of_preimmersion x y f a.toMul
  exact ⟨QuotientAddGroup.mk (Additive.ofMul t),
    congrArg (fun v => QuotientAddGroup.mk' K (Additive.ofMul v)) ht⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
