/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CurveRestriction

/-! # Characters unramified on the curves of the fibres -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] [Finite k] {X Y S B C : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    {T : Type v} [AddCommGroup T] (θ : Classes p →+ T)

/-- Restriction to the idèle presentation of a smooth test curve,
including curves which are not finite over the target. -/
def restrictCurve (c : C ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (i : C ⟶ X) [LocallyOfFiniteType i] (hi : i ≫ p = c) : CurveClasses c →+ T :=
  (θ.comp (mapClasses c p i hi)).comp (curveEquiv c).symm.toAddEquiv.toAddMonoidHom

theorem restrictCurve_fieldClass (c : C ⟶ Spec (.of k)) [IsCurve k c]
    [SmoothOfRelativeDimension 1 c] (i : C ⟶ X) [LocallyOfFiniteType i] (hi : i ≫ p = c)
    {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ C) :
    restrictCurve p θ c i hi (curveEquiv c (fieldClass c x)) = θ (fieldClass p (x ≫ i)) := by
  change θ (mapClasses c p i hi ((curveEquiv c).symm _)) = _
  rw [ContinuousAddEquiv.symm_apply_apply, mapClasses_fieldClass]

/-- Every ordinary boundary unit on every smooth vertical curve
belongs to the kernel. The map to the base need not be proper. -/
def VerticalUnits (f : X ⟶ S) : Prop :=
  ∀ {C : Scheme.{u}} (c : C ⟶ Spec (.of k)) [IsCurve k c] [SmoothOfRelativeDimension 1 c]
    (i : C ⟶ X) [LocallyOfFiniteType i] (hi : i ≫ p = c),
    (Set.range (i ≫ f)).Subsingleton → curveUnits c ≤ (restrictCurve p θ c i hi).ker

variable [TopologicalSpace T] [DiscreteTopology T] (hθ : Continuous θ)

include hθ in
omit [DiscreteTopology T] in
theorem continuous_restrictCurve (c : C ⟶ Spec (.of k)) [IsCurve k c]
    [SmoothOfRelativeDimension 1 c] (i : C ⟶ X) [LocallyOfFiniteType i] (hi : i ≫ p = c) :
    Continuous (restrictCurve p θ c i hi) :=
  (hθ.comp (continuous_mapClasses c p i hi)).comp (curveEquiv c).symm.continuous

include hθ in
/-- The characteristic-primary part of a tame character is unramified
on every curve, hence on the fibres of any family. -/
theorem verticalUnits_of_primary (h : wildSubgroup p ≤ θ.ker)
    (hp : ∀ a, ∃ m : ℕ, ringChar k ^ m • θ a = 0) (f : X ⟶ S) : VerticalUnits p θ f := by
  intro C c _ _ i _ hi _
  let ψ := restrictCurve p θ c i hi
  have hw : curveWild c ≤ ψ.ker := fun _ ha =>
    h (wildSubgroup_le_comap_mapClasses c p i hi (curveEquiv_symm_mem_wild c ha))
  have ho : IsOpen (ψ.ker : Set (CurveClasses c)) :=
    (isOpen_discrete {0}).preimage (continuous_restrictCurve p θ hθ c i hi)
  intro a ha
  obtain ⟨n, hn, he⟩ := (curveWild_le_iff c ψ.ker ho).mp hw a ha
  have h₁ : n • ψ a = 0 := (map_nsmul ψ n a).symm.trans he
  have h₂ : ∃ m : ℕ, ringChar k ^ m • ψ a = 0 :=
    hp (mapClasses c p i hi ((curveEquiv c).symm a))
  obtain ⟨m, hm⟩ := h₂
  have hd := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h₁) (addOrderOf_dvd_of_nsmul_eq_zero hm)
  rw [(hn.pow_right m).gcd_eq_one] at hd
  change ψ a = 0
  simpa only [one_smul] using addOrderOf_dvd_iff_nsmul_eq_zero.mp hd

variable (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (j : Y ⟶ X) [LocallyOfFiniteType j] (hj : j ≫ p = q)

include hθ in
theorem restrictCurve_comp (c : C ⟶ Spec (.of k)) [IsCurve k c]
    [SmoothOfRelativeDimension 1 c] (a : C ⟶ Y) [LocallyOfFiniteType a] (ha : a ≫ q = c) :
    restrictCurve q (θ.comp (mapClasses q p j hj)) c a ha =
      restrictCurve p θ c (a ≫ j) (by rw [Category.assoc, hj, ha]) := by
  have := LocallyOfFiniteType.jacobsonSpace p
  have := LocallyOfFiniteType.jacobsonSpace q
  apply curve_hom_ext c
    (continuous_restrictCurve q _ (hθ.comp (continuous_mapClasses _ _ _ _)) _ _ _)
    (continuous_restrictCurve p θ hθ _ _ _)
  intro b
  rw [← curveEquiv_cycles]
  change θ (mapClasses q p j hj (mapClasses c q a ha ((curveEquiv c).symm _))) =
    θ (mapClasses c p (a ≫ j) _ ((curveEquiv c).symm _))
  rw [ContinuousAddEquiv.symm_apply_apply, mapClasses_cycles, mapClasses_cycles,
    mapClasses_cycles, ZeroCycle.push_comp, AddMonoidHom.comp_apply]

include hθ in
theorem VerticalUnits.comp {f : X ⟶ S} (h : VerticalUnits p θ f)
    (g : Y ⟶ B) (b : B ⟶ S) (he : j ≫ f = g ≫ b) :
    VerticalUnits q (θ.comp (mapClasses q p j hj)) g := by
  intro C c _ _ a _ ha hs
  rw [restrictCurve_comp p θ hθ]
  apply h
  rw [Category.assoc, he, ← Category.assoc]
  change (Set.range (b ∘ (a ≫ g))).Subsingleton
  rw [Set.range_comp]
  exact hs.image _

end HigherDimensionalClassFieldTheory.Wiesend
