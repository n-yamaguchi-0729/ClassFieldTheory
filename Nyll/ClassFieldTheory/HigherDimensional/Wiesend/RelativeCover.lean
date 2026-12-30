/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeMonodromy
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.NormClassification

/-! # Relative tameness detected on finite curve tests -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian
open scoped FintypeCatDiscrete

namespace HigherDimensionalClassFieldTheory.Wiesend

attribute [local instance] EtaleFundamentalGroups.Inertia.smoothOpenCurve

variable {k : Type u} [Field k] {X R : Scheme.{u}} (p : X ⟶ Spec (.of k)) (g : X ⟶ R)

/-- Tameness over the base expressed by triviality of each local
wild inertia action on every sheet, including for non-Galois covers. -/
def RelativeTameCover (W : FiniteEtale X) : Prop :=
  ∀ T : RelativePlace p g, ∀ γ ∈ T.inertia, ∀ w : (fiber (T.point ≫ T.i)).obj W,
    fundamentalGroupHom T.i T.point γ ∈ MulAction.stabilizer π₁ᵉᵗ(T.point ≫ T.i) w

/-- Equivalently the actual pullback to each test curve is tame at
each place with centre on the base. -/
theorem relativeTameCover_iff (W : FiniteEtale X) :
    RelativeTameCover p g W ↔ ∀ T : RelativePlace p g,
      ∀ w : (fiber T.point).obj ((pullback T.i).obj W),
        T.inertia ≤ MulAction.stabilizer π₁ᵉᵗ(T.point) w := by
  constructor
  · intro h T a γ hγ
    let t := pullbackFiberIso T.i T.point
    let w := (t.app W).hom a
    have ha : transportedPointOfCompIso (pullback T.i) t W w = a :=
      FintypeCat.hom_inv_id_apply (t.app W) a
    rw [← ha, stabilizer_transportedPointOfCompIso]
    exact h T γ hγ w
  · intro h T γ hγ w
    change γ ∈ (MulAction.stabilizer π₁ᵉᵗ(T.point ≫ T.i) w).comap
      (autHomOfCompIso (pullback T.i) (pullbackFiberIso _ T.point)).toMonoidHom
    rw [← stabilizer_transportedPointOfCompIso (pullback T.i) (pullbackFiberIso _ T.point)]
    exact h T _ hγ

variable [IsIntegral X] {W V : FiniteEtale X}

theorem RelativeTameCover.of_hom {p : X ⟶ Spec (.of k)} {g : X ⟶ R}
    [ConnectedSpace W.left] [IsGalois V]
    (h : RelativeTameCover p g W) (f : W ⟶ V) : RelativeTameCover p g V := by
  intro T γ hγ v
  let F := fiber (T.point ≫ T.i)
  let a := fundamentalGroupHom T.i T.point γ
  have : IsConnected W := isConnected_of_connectedSpace_left W
  obtain ⟨w, rfl⟩ := surjective_of_nonempty_fiber_of_isConnected F f v
  have hw : a.asIso.hom.app W w = w := h T γ hγ w
  change a.asIso.hom.app V (F.map f w) = F.map f w
  exact (ConcreteCategory.congr_hom (a.asIso.hom.naturality f) w).trans
    (congrArg (F.map f) hw)

variable [Finite k] [Smooth p] [QuasiCompact p] [IsSeparated p]

/-- For an abelian cover the relative tame condition tests exactly
the principal units in the full norm subgroup. -/
theorem relativeTameCover_iff_wild_le (V : FiniteEtale X) [IsGalois V]
    [IsMulCommutative (Aut V)] :
    RelativeTameCover p g V ↔ relativeWild p g ≤ normSubgroup p V := by
  have : ConnectedSpace V.left := connectedSpace_left_of_isConnected V
  let z := X.genericExtensionMorphism (AlgebraicClosure X.functionField)
  let v := (V.left.algClosedPoint (Classical.arbitrary V.left)).hom
  have h (T : RelativePlace p g) (γ : π₁ᵉᵗ(T.point)) (a : CurveClasses (T.j ≫ T.d))
      (he : TopologicalAbelianization.mk _ γ = (curveArtin (T.j ≫ T.d) T.point a).toMul)
      (w : (fiber (T.point ≫ T.i)).obj V) :
      fundamentalGroupHom T.i T.point γ ∈ MulAction.stabilizer π₁ᵉᵗ(T.point ≫ T.i) w ↔
        fromTest p _ T.i T.hi a ∈ normSubgroup p V := by
    let t := (nonempty_fiber_iso (T.point ≫ T.i) z).some
    let w' := (t.app V).hom w
    have hw : (t.app V).inv w' = w := FintypeCat.hom_inv_id_apply (t.app V) w
    rw [mem_normSubgroup_iff p z V v, ← reciprocity_fromTest p z _ _ T.hi T.point,
      ← he, abelianFundamentalGroupHom_mk T.point T.i z t, ← hw,
      stabilizer_of_fiberIso_inv V _ _ t w', ← abelianCover_comap_range_eq_stabilizer z V v w']
    rfl
  rw [relativeWild_le_iff]
  constructor
  · intro ht T a ha
    obtain ⟨γ, hγ, he⟩ := (T.inertia_iff _).mpr ⟨a, ha, rfl⟩
    exact (h T γ a he (Classical.arbitrary _)).mp (ht T γ hγ _)
  · intro ht T γ hγ w
    obtain ⟨a, ha, he⟩ := (T.inertia_iff _).mp ⟨γ, hγ, rfl⟩
    exact (h T γ a he.symm w).mpr (ht T ha)

variable {p g} [ConnectedSpace W.left]

theorem RelativeTameCover.wild_le (h : RelativeTameCover p g W) :
    relativeWild p g ≤ normSubgroup p W := by
  let z := X.genericExtensionMorphism (AlgebraicClosure X.functionField)
  obtain ⟨T, _, _, ⟨e⟩, ht, _⟩ := exists_maximal_abelian_norm_subcover (p := p) z W
  rw [← ht, ← relativeTameCover_iff_wild_le]
  exact h.of_hom e

end HigherDimensionalClassFieldTheory.Wiesend
