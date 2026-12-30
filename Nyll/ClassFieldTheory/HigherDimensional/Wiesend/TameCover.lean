/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.WildMonodromy
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.NormClassification

/-! # Tame covers and norm groups on the full class group -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open EtaleFundamentalGroups.Tame ProCGroups.Abelian
open scoped FintypeCatDiscrete

namespace HigherDimensionalClassFieldTheory.Wiesend

section
variable {k : Type u} [Field k]
    {X : Scheme.{u}} (p : X ⟶ Spec (.of k))

/-- A finite étale cover is tame if all the normalized curve tests have
trivial wild monodromy. No commutativity is required. -/
def TameCover (V : FiniteEtale X) : Prop :=
  ∀ C : ClosedCurve p, let y :=
    C.normalized.genericExtensionMorphism (SeparableClosure C.normalized.functionField)
    ∀ γ : π₁ᵉᵗ(y), IsWildLoop C.base γ →
      ∀ w : (fiber (y ≫ C.inclusion)).obj V,
        fundamentalGroupHom C.inclusion y γ ∈ MulAction.stabilizer π₁ᵉᵗ(y ≫ C.inclusion) w

/-- Equivalently, every pullback belongs to the Galois category of
finite tame covers of the curve with its smooth compactification. -/
theorem tameCover_iff (V : FiniteEtale X) :
    TameCover p V ↔ ∀ (C : ClosedCurve p) (D : Scheme.{u}) [IsIntegral D]
      (d : D ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 d] [IsProper d]
      (j : C.normalized ⟶ D) [IsOpenImmersion j], j ≫ d = C.base →
        IsTame d j ((pullback C.inclusion).obj V) := by
  constructor
  · intro h C D _ d _ _ j _ hj
    let y := C.normalized.genericExtensionMorphism (SeparableClosure C.normalized.functionField)
    apply (trivialMonodromy_iff (fiber y) _ _).mpr
    intro γ hγ a
    rw [← tameProjection_ker d j] at hγ
    let t := pullbackFiberIso C.inclusion y
    let w := (t.app V).hom a
    have ha : transportedPointOfCompIso (pullback C.inclusion) t V w = a :=
      FintypeCat.hom_inv_id_apply (t.app V) a
    change γ ∈ MulAction.stabilizer π₁ᵉᵗ(y) a
    rw [← ha, stabilizer_transportedPointOfCompIso]
    exact h C γ ⟨D, inferInstance, d, inferInstance, inferInstance, j, inferInstance, hj, hγ⟩ w
  · rintro h C y γ ⟨D, _, d, _, _, j, _, hj, hγ⟩ w
    have hg := (trivialMonodromy_iff (fiber y) _ _).mp (h C D d j hj)
    rw [← tameProjection_ker d j] at hg
    change γ ∈ (MulAction.stabilizer π₁ᵉᵗ(y ≫ C.inclusion) w).comap
      (autHomOfCompIso (pullback C.inclusion) (pullbackFiberIso _ y)).toMonoidHom
    rw [← stabilizer_transportedPointOfCompIso (pullback C.inclusion) (pullbackFiberIso _ y)]
    exact hg γ hγ _

variable {p} {W V : FiniteEtale X} [IsIntegral X]

/-- Tameness descends to connected subcovers. -/
theorem TameCover.of_hom [ConnectedSpace W.left] [IsGalois V]
    (h : TameCover p W) (f : W ⟶ V) : TameCover p V := by
  intro C y γ hγ v
  let F := fiber (y ≫ C.inclusion)
  let g := fundamentalGroupHom C.inclusion y γ
  have : IsConnected W := isConnected_of_connectedSpace_left W
  obtain ⟨w, rfl⟩ := surjective_of_nonempty_fiber_of_isConnected F f v
  have hw : g.asIso.hom.app W w = w := h C γ hγ w
  change g.asIso.hom.app V (F.map f w) = F.map f w
  exact (ConcreteCategory.congr_hom (g.asIso.hom.naturality f) w).trans
    (congrArg (F.map f) hw)

end

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [Smooth p] [QuasiCompact p]
    [IsSeparated p] (V : FiniteEtale X) [IsGalois V] [IsMulCommutative (Aut V)]

/-- An abelian cover is tame precisely when all principal units are norms. -/
theorem tameCover_iff_wild_le :
    TameCover p V ↔ wildSubgroup p ≤ normSubgroup p V := by
  have : ConnectedSpace V.left := connectedSpace_left_of_isConnected V
  let z := X.genericExtensionMorphism (AlgebraicClosure X.functionField)
  let v := (V.left.algClosedPoint (Classical.arbitrary V.left)).hom
  have h (C : ClosedCurve p) :
      let y := C.normalized.genericExtensionMorphism (SeparableClosure C.normalized.functionField)
      ∀ (γ : π₁ᵉᵗ(y)) (a : CurveClasses C.base),
        TopologicalAbelianization.mk _ γ = (curveArtin C.base y a).toMul →
        ∀ w : (fiber (y ≫ C.inclusion)).obj V,
          fundamentalGroupHom C.inclusion y γ ∈ MulAction.stabilizer π₁ᵉᵗ(y ≫ C.inclusion) w ↔
            fromCurve p C a ∈ normSubgroup p V := by
    intro y γ a he w
    let t := (nonempty_fiber_iso (y ≫ C.inclusion) z).some
    let w' := (t.app V).hom w
    have hw : (t.app V).inv w' = w := FintypeCat.hom_inv_id_apply (t.app V) w
    rw [mem_normSubgroup_iff p z V v, ← reciprocity_fromCurve p z C y,
      ← he, abelianFundamentalGroupHom_mk y C.inclusion z t, ← hw,
      stabilizer_of_fiberIso_inv V _ _ t w', ← abelianCover_comap_range_eq_stabilizer z V v w']
    rfl
  rw [wildSubgroup_le_iff]
  constructor
  · intro ht C a ha
    obtain ⟨γ, hγ, he⟩ := (wildLoop_image_iff C.base _).mpr ⟨a, ha, rfl⟩
    exact (h C γ a he (Classical.arbitrary _)).mp (ht C γ hγ _)
  · intro ht C _ γ hγ w
    obtain ⟨a, ha, he⟩ := (wildLoop_image_iff C.base _).mp ⟨γ, hγ, rfl⟩
    exact (h C γ a he.symm w).mpr (ht C ha)

variable {p} {W : FiniteEtale X} [ConnectedSpace W.left]

theorem TameCover.wild_le (h : TameCover p W) :
    wildSubgroup p ≤ normSubgroup p W := by
  let z := X.genericExtensionMorphism (AlgebraicClosure X.functionField)
  obtain ⟨T, _, _, ⟨e⟩, ht, _⟩ := exists_maximal_abelian_norm_subcover (p := p) z W
  rw [← ht, ← tameCover_iff_wild_le]
  exact h.of_hom e

end HigherDimensionalClassFieldTheory.Wiesend
