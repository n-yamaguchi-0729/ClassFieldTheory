/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.Characters
public import Nyll.GaloisCohomology.Topology.FrobeniusPowers

/-! # Labelled characters and comparison with a global character -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian GaloisCohomology

namespace AlgebraicGeometry.FiniteEtale.CoveringDatum.Characters

variable {k E L Ω : Type u} [Field k] [Finite k] [Field E] [Finite E]
    [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]
    {X Y : Scheme.{u}} [IsIntegral X] {p : X ⟶ Spec (.of k)}
    {T : Type v} [CommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (χ : Characters p T) {z : Spec (.of Ω) ⟶ X}

local notation "B" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "Ab" => TopologicalAbelianization.mk
local notation "Fr" F:max => FiniteField.frobeniusAlgEquivOfAlgebraic F (SeparableClosure F)

/-- The label of a finite-field-valued point is the value at arithmetic Frobenius. -/
def value (x : Spec (.of E) ⟶ X) : T := let := Fintype.ofFinite E; χ.point x (Fr E)

omit [DiscreteTopology T] [IsIntegral X] [Finite k] in
theorem curve_value [IsIntegral Y] (i : Y ⟶ X) [IsFinite i]
    [SmoothOfRelativeDimension 1 (i ≫ p)] (w : Spec (.of L) ⟶ Y)
    (x : Spec (.of E) ⟶ Y) {g : π₁ᵉᵗ(w)} (hg : IsFieldFrobenius w x g) :
    χ.curve i w g = χ.value (x ≫ i) := by
  let := Fintype.ofFinite E
  obtain ⟨s, rfl⟩ := hg.exists_path (SeparableClosure E)
  exact DFunLike.congr_fun (χ.compat i w x s) (Fr E)

/-- A global character realizes the labels if it takes their prescribed
values at all field-valued points. -/
def Realizes (ψ : B →ₜ* T) : Prop :=
  ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X),
    ψ (fieldPointFrobenius z x) = χ.value x

private theorem gal_ext (F : Type u) [Field F] [Finite F]
    (a b : Gal(SeparableClosure F/F) →ₜ* T)
    (h : let := Fintype.ofFinite F; a (Fr F) = b (Fr F)) : a = b := by
  let := Fintype.ofFinite F
  apply DFunLike.coe_injective
  apply (denseRange_frobenius_pow F (SeparableClosure F)).equalizer a.continuous b.continuous
  funext n
  change a (Fr F ^ n) = b (Fr F ^ n)
  rw [map_pow, map_pow, show a (Fr F) = b (Fr F) from h]

/-- Divide by the restriction of a global character on each curve and
point. Compatibility on the full Galois groups follows from the single
Frobenius equation at each point. -/
def difference (ψ : B →ₜ* T) : Characters p T where
  point := by
    intro F _ _ x
    let s := (nonempty_fiber_iso (Spec.algebraMap F (SeparableClosure F) ≫ x) z).some
    exact χ.point x / ((ψ.comp (TopologicalAbelianization.mkₜ _)).comp
      (repointedFieldPointGaloisHom F (SeparableClosure F) x z s))
  curve := by
    intro C _ i _ _ K _ _ w
    exact χ.curve i w / ((ψ.comp (abelianFundamentalGroupHom w i z)).comp
      (TopologicalAbelianization.mkₜ _))
  compat := by
    intro C _ i _ _ K _ _ w F _ _ x s
    let := Fintype.ofFinite F
    let t := (nonempty_fiber_iso (Spec.algebraMap F (SeparableClosure F) ≫ (x ≫ i)) z).some
    let a := repointedFieldPointGaloisHom F (SeparableClosure F) x w s
    let b := repointedFieldPointGaloisHom F (SeparableClosure F) (x ≫ i) z t
    have ha : IsFieldFrobenius w x (a (Fr F)) :=
      ⟨SeparableClosure F, inferInstance, inferInstance, inferInstance, inferInstance, s, rfl⟩
    have hb : IsFieldFrobenius z (x ≫ i) (b (Fr F)) :=
      ⟨SeparableClosure F, inferInstance, inferInstance, inferInstance, inferInstance, t, rfl⟩
    apply gal_ext F
    change χ.curve i w (a (Fr F)) / ψ (abelianFundamentalGroupHom w i z (Ab _ (a (Fr F)))) =
      χ.point (x ≫ i) (Fr F) / ψ (Ab _ (b (Fr F)))
    rw [χ.curve_value i w x ha, ha.abelian, hb.abelian, fieldPointFrobenius_map]
    rfl

omit [Finite k] in
theorem difference_value (ψ : B →ₜ* T) (x : Spec (.of E) ⟶ X) :
    (χ.difference ψ).value x = χ.value x / ψ (fieldPointFrobenius z x) := by
  let := Fintype.ofFinite E
  let s := (nonempty_fiber_iso (Spec.algebraMap E (SeparableClosure E) ≫ x) z).some
  rw [fieldPointFrobenius_eq z x (SeparableClosure E) s]
  rfl

end AlgebraicGeometry.FiniteEtale.CoveringDatum.Characters
