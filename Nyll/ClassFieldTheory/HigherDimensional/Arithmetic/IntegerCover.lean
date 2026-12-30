/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.RealPoints
public import Nyll.EtaleFundamentalGroups.GeometricFiber.FundamentalGroup
public import Nyll.SchemeTheory.RingTheory.AlgebraicallyClosedLift
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Abelian Galois covers furnished by integral number field models -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]
variable (L : Type u) [Field L] [NumberField L] [Algebra K L]

open CategoryTheory CategoryTheory.PreGaloisCategory AlgebraicGeometry
open AlgebraicGeometry.FiniteEtale NumberField

theorem numberPoint_injective : Function.Injective (numberPoint K) := by
  intro φ ψ he
  have h := Spec.map_injective he
  apply IsFractionRing.ringHom_ext (A := 𝓞 K)
  intro x
  exact congrArg ULift.down (ConcreteCategory.congr_hom h x)

local notation "b" => Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 L)))

omit [NumberField K] [NumberField L] in
/-- The automorphism of the integral model, contravariant in the field action. -/
def integerAction (g : Gal(L/K)) : Spec (.of (𝓞 L)) ≅ Spec (.of (𝓞 L)) :=
  Scheme.Spec.mapIso (RingOfIntegers.mapRingEquiv g.toRingEquiv).toCommRingCatIso.op

omit [NumberField K] [NumberField L] in
theorem integerAction_comp (g : Gal(L/K)) : (integerAction K L g).hom ≫ b = b := by
  change Spec.map (CommRingCat.ofHom (RingOfIntegers.mapRingHom g.toAlgHom.toRingHom)) ≫ _ = _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fun r => Subtype.ext (g.commutes (r : K))

omit [NumberField K] [NumberField L] in
theorem integerAction_mul (g h : Gal(L/K)) :
    (integerAction K L g).hom ≫ (integerAction K L h).hom = (integerAction K L (g * h)).hom := by
  change Spec.map (CommRingCat.ofHom (RingOfIntegers.mapRingHom g.toAlgHom.toRingHom)) ≫
    Spec.map (CommRingCat.ofHom (RingOfIntegers.mapRingHom h.toAlgHom.toRingHom)) = _
  rw [← Spec.map_comp]
  rfl

variable {T : Scheme.{u}} [ConnectedSpace T] (j : T ⟶ Spec (.of (𝓞 K))) [Mono j]
    (W : FiniteEtale T) (i : W.left ⟶ Spec (.of (𝓞 L))) [IsIso i]
    (he : W.hom ≫ j = i ≫ Spec.map (CommRingCat.ofHom (algebraMap (𝓞 K) (𝓞 L))))

/-- Deck transformation on an isomorphic integral model. -/
def integerDeck (g : Gal(L/K)) (h : W.hom ≫ j = i ≫ b) : Aut W :=
  Aut.of <| MorphismProperty.Over.isoMk
    (asIso i ≪≫ integerAction K L g ≪≫ (asIso i).symm)
    (by
      rw [← cancel_mono j, Category.assoc, h]
      change (i ≫ _ ≫ inv i) ≫ _ = _
      rw [Category.assoc, Category.assoc, IsIso.inv_hom_id_assoc, integerAction_comp])

omit [NumberField K] [NumberField L] [ConnectedSpace T] in
theorem integerDeck_left (g : Gal(L/K)) :
    (integerDeck K L j W i g he).asIso.hom.left ≫ i = i ≫ (integerAction K L g).hom := by
  change (i ≫ _ ≫ inv i) ≫ i = _
  simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]

variable [IsAbelianGalois K L]

include he in
omit [ConnectedSpace T] in
/-- Complex geometric fibres are transitive under the actual Galois group. -/
theorem integerDeck_transitive (z : Spec (.of (ULift.{u} ℂ)) ⟶ T)
    [IsSepClosed (ULift.{u} ℂ)] (x y : (fiber z).obj W) :
    ∃ g : Gal(L/K), integerDeck K L j W i g he • x = y := by
  let e := fiberObjEquivHom z W
  obtain ⟨φ, hφ⟩ := numberPoint_surjective L ((e x).left ≫ i)
  obtain ⟨ψ, hψ⟩ := numberPoint_surjective L ((e y).left ≫ i)
  have h : φ.comp (algebraMap K L) = ψ.comp (algebraMap K L) := by
    apply numberPoint_injective
    rw [← numberPoint_comp, ← numberPoint_comp, hφ, hψ, Category.assoc, Category.assoc,
      ← he, ← Category.assoc, ← Category.assoc, Over.w, Over.w]
  obtain ⟨g, hg⟩ := ComplexEmbedding.exists_comp_symm_eq_of_comp_eq φ ψ h
  refine ⟨g.symm, e.injective ?_⟩
  change fiberObjEquivHom z W ((fiber z).map (integerDeck K L j W i g.symm he).asIso.hom x) =
    e y
  rw [← fiberObjEquivHom_naturality]
  apply Over.OverMorphism.ext
  rw [← cancel_mono i]
  change ((e x).left ≫ _) ≫ i = _
  rw [Category.assoc, integerDeck_left, ← Category.assoc, ← hφ, ← hψ, ← hg]
  change complexPoint _ ≫ Spec.map (CommRingCat.ofHom
    (RingOfIntegers.mapRingHom g.symm.toAlgHom.toRingHom)) = _
  rw [complexPoint_comp]
  rfl

include he in
/-- Both Galoisness and commutativity descend to the finite étale model. -/
theorem integerCover_abelian [ConnectedSpace W.left] :
    IsGalois W ∧ IsMulCommutative (Aut W) := by
  have : IsAlgClosed (ULift.{u} ℂ) := IsAlgClosed.ulift
  let z : Spec (.of (ULift.{u} ℂ)) ⟶ T :=
    numberPoint L (Classical.arbitrary _) ≫ inv i ≫ W.hom
  have := isConnected_of_connectedSpace_left W
  have hG : IsGalois W := by
    refine (isGalois_iff_pretransitive (fiber z) W).mpr ⟨fun x y => ?_⟩
    obtain ⟨g, hg⟩ := integerDeck_transitive K L j W i he z x y
    exact ⟨_, hg⟩
  have hs : Function.Surjective (fun g => integerDeck K L j W i g he) := by
    intro a
    let x : (fiber z).obj W := Classical.arbitrary _
    obtain ⟨g, hg⟩ := integerDeck_transitive K L j W i he z x (a • x)
    exact ⟨g, (evaluationEquivOfIsGalois (fiber z) _ x).injective hg⟩
  refine ⟨hG, isMulCommutative_iff.mpr ?_⟩
  intro a d
  obtain ⟨g, rfl⟩ := hs a
  obtain ⟨k, rfl⟩ := hs d
  apply Aut.ext
  apply Iso.ext
  apply MorphismProperty.Comma.Hom.ext'
  apply Over.OverMorphism.ext
  rw [← cancel_mono i]
  change ((integerDeck K L j W i k he).asIso.hom.left ≫
    (integerDeck K L j W i g he).asIso.hom.left) ≫ i =
    ((integerDeck K L j W i g he).asIso.hom.left ≫
      (integerDeck K L j W i k he).asIso.hom.left) ≫ i
  rw [Category.assoc, Category.assoc, integerDeck_left, integerDeck_left, ← Category.assoc,
    ← Category.assoc, integerDeck_left, integerDeck_left, Category.assoc, Category.assoc,
    integerAction_mul, integerAction_mul, isMulCommutative_iff.mp inferInstance k g]

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
