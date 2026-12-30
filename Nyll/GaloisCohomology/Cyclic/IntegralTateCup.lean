module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Mathlib.Algebra.Ring.NegOnePow
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Nyll.GaloisCohomology.Cyclic.IntegralTateAbelianization
public import Nyll.GaloisCohomology.Cyclic.IntegralTateDimensionShift
public import Nyll.GaloisCohomology.Cyclic.IntegralTateDimensionShiftNaturality
public import Nyll.GaloisCohomology.Cyclic.IntegralTateInducedShift
public import Nyll.GaloisCohomology.Cyclic.IntegralTateInducedShiftNaturality
public import Nyll.GaloisCohomology.Cyclic.IntegralTateTensorNorm
public import Nyll.GaloisCohomology.Cyclic.IntegralTateTensorShift
public import Nyll.GaloisCohomology.Cyclic.IntegralTateTensorUnit
public import Nyll.GaloisCohomology.GroupTheory.RepresentationUniverseLift

/-!
# Integral Tate cup products in all bidegrees

The cup product starts from the actual tensor map on a fixed representative
in degree zero. The induced and coinduced sequences then shift in the right
variable. The sign in each step is the sign of the left degree.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open scoped RepTensor TensorProduct

namespace Rep

/-- Lifting the original tensor representation is equivalent to tensoring
the two lifts. The comparison sends an elementary tensor to its lift. -/
def universeLiftIntegerTensorIso {G : Type u} [Group G] (A B : Rep.{v} ℤ G) :
    (universeLiftFunctor ℤ G).obj A ⊗ᵣ (universeLiftFunctor ℤ G).obj B ≅
      (universeLiftFunctor ℤ G).obj (A ⊗ᵣ B) := by
  let F := universeLiftFunctor ℤ G
  let A' := F.obj A
  let B' := F.obj B
  let : Module ℤ (A' ⊗ᵣ B') := (A' ⊗ᵣ B').hV2
  let : Module ℤ (F.obj (A ⊗ᵣ B)) := (F.obj (A ⊗ᵣ B)).hV2
  let lower (X : Rep.{v} ℤ G) : F.obj X ≃ₗ[ℤ] X :=
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e : (A' ⊗ᵣ B' : Rep.{max u v} ℤ (ULift.{v} G)) ≃ₗ[ℤ] F.obj (A ⊗ᵣ B) :=
    (TensorProduct.congr (lower A) (lower B)).trans (lower (A ⊗ᵣ B)).symm
  let iso {P Q : Rep.{max u v} ℤ (ULift.{v} G)} (b : P ≃ₗ[ℤ] Q)
      (h : ∀ σ, b.toLinearMap.comp (P.ρ σ) = (Q.ρ σ).comp b.toLinearMap) : P ≅ Q :=
    Rep.mkIso (Representation.Equiv.mk b h)
  refine iso e ?_
  intro g
  apply TensorProduct.ext'
  intro a b
  change e (TensorProduct.map (A'.ρ g) (B'.ρ g) (a ⊗ₜ[ℤ] b)) =
    (F.obj (A ⊗ᵣ B)).ρ g (e (a ⊗ₜ[ℤ] b))
  rw [TensorProduct.map_tmul]
  change ULift.up (A.ρ g.down a.down ⊗ₜ[ℤ] B.ρ g.down b.down) =
    ULift.up (TensorProduct.map (A.ρ g.down) (B.ρ g.down) (a.down ⊗ₜ[ℤ] b.down))
  exact congrArg ULift.up (TensorProduct.map_tmul (A.ρ g.down) (B.ρ g.down) a.down b.down).symm

end Rep

namespace IntegralGroupCohomology.Universe

variable {G : Type u} [Group G] [Fintype G]

/-- An additive map over the original integer modules is linear for their
given scalar actions. -/
def integerModuleLinearMap {A B : ModuleCat.{u} ℤ} (f : A →+ B) : A →ₗ[ℤ] B where
  toFun := f
  map_add' := f.map_add
  map_smul' z x := (congrArg f (int_smul_eq_zsmul A.isModule z x)).trans
    ((map_zsmul f z x).trans (int_smul_eq_zsmul B.isModule z (f x)).symm)

/-- Precompose the arguments and postcompose the value of an integer
bilinear map using the original bundled modules. -/
def integerBilinearMapAlong {A A' B B' C C' : ModuleCat.{u} ℤ}
    (f : A →ₗ[ℤ] B →ₗ[ℤ] C) (a : A' →ₗ[ℤ] A) (b : B' →ₗ[ℤ] B) (c : C →ₗ[ℤ] C') :
    A' →ₗ[ℤ] B' →ₗ[ℤ] C' := by
  let p : A' →+ (B' →ₗ[ℤ] C') :=
    { toFun := fun x => c.comp ((f (a x)).comp b)
      map_zero' := by
        apply LinearMap.ext
        intro y
        change c (f (a 0) (b y)) = 0
        simp only [map_zero, LinearMap.zero_apply]
      map_add' := fun x x' => by
        apply LinearMap.ext
        intro y
        change c (f (a (x + x')) (b y)) = c (f (a x) (b y)) + c (f (a x') (b y))
        simp only [map_add, LinearMap.add_apply] }
  exact
    { toFun := p
      map_add' := p.map_add
      map_smul' := fun z x =>
        (congrArg p (int_smul_eq_zsmul A'.isModule z x)).trans (map_zsmul p z x) }

theorem integerBilinearMapAlong_apply {A A' B B' C C' : ModuleCat.{u} ℤ}
    (f : A →ₗ[ℤ] B →ₗ[ℤ] C) (a : A' →ₗ[ℤ] A) (b : B' →ₗ[ℤ] B) (c : C →ₗ[ℤ] C')
    (x : A') (y : B') : integerBilinearMapAlong f a b c x y = c (f (a x) (b y)) := rfl

/-- The linear transport between two equal Tate degrees of the same coefficient. -/
def tateDegreeEquiv (A : Rep.{u} ℤ G) {i j : ℤ} (h : i = j) :
    tate A i ≃ₗ[ℤ] tate A j :=
  (eqToIso (congrArg (tate A) h)).toLinearEquiv

/-- Propagate data outwards along the integer line. Each edge is traversed
only in the direction away from the chosen initial value at zero. -/
def fromOrigin {F : ℤ → Type*} (z : F 0)
    (up : ∀ i, F i → F (i + 1)) (down : ∀ i, F (i + 1) → F i) (q : ℤ) : F q :=
  match q with
  | .ofNat n => Nat.rec (motive := fun m => F (Int.ofNat m)) z (fun m => up m) n
  | .negSucc n => Nat.rec (motive := fun m => F (Int.negSucc m)) (down (Int.negSucc 0) z)
      (fun m => down (Int.negSucc (m + 1))) n

private theorem fromOrigin_up {F : ℤ → Type*} (z : F 0)
    (up : ∀ i, F i → F (i + 1)) (down : ∀ i, F (i + 1) → F i) {i : ℤ} (hi : 0 ≤ i) :
    fromOrigin z up down (i + 1) = up i (fromOrigin z up down i) := by
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  rfl

private theorem fromOrigin_down {F : ℤ → Type*} (z : F 0)
    (up : ∀ i, F i → F (i + 1)) (down : ∀ i, F (i + 1) → F i) {i : ℤ} (hi : i < 0) :
    fromOrigin z up down i = down i (fromOrigin z up down (i + 1)) := by
  obtain ⟨n, rfl⟩ := Int.eq_negSucc_of_lt_zero hi
  cases n <;> rfl

/-- Keep the target degree universally quantified so that each boundary
can choose the degree required by its own source. -/
abbrev CupRow (A : Rep.{u} ℤ G) (p q : ℤ) :=
  ∀ (B : Rep.{u} ℤ G) (r : ℤ), p + q = r →
    (tate A p →ₗ[ℤ] tate B q →ₗ[ℤ] tate (A ⊗ᵣ B) r)

/-- The tensor pairing in right degree zero. -/
def cupRowZero (A : Rep.{u} ℤ G) (p : ℤ) : CupRow A p 0 :=
  fun B _ h => integerBilinearMapAlong (tensorCupZeroRight A B p) LinearMap.id LinearMap.id
    (tateDegreeEquiv (A ⊗ᵣ B) ((add_zero p).symm.trans h)).toLinearMap

/-- Raise the right degree by the signed coinduction boundary. -/
def cupRowUp (A : Rep.{u} ℤ G) (p i : ℤ) (row : CupRow A p i) :
    CupRow A p (i + 1) :=
  fun B _ h =>
    let boundary := tensorCoindShiftEquiv A B (p + i)
    let target := tateDegreeEquiv (A ⊗ᵣ B) ((add_assoc p i 1).trans h)
    integerBilinearMapAlong (row (Rep.coindShiftUp B) (p + i) rfl)
      LinearMap.id (coindShiftUpEquiv B i).symm.toLinearMap
      ((p.negOnePow : ℤ) • (boundary.trans target).toLinearMap)

/-- Lower the right degree by the signed induction boundary. -/
def cupRowDown (A : Rep.{u} ℤ G) (p i : ℤ) (row : CupRow A p (i + 1)) :
    CupRow A p i :=
  fun B r h =>
    integerBilinearMapAlong (row (Rep.indShiftDown B) (r + 1) (by omega))
      LinearMap.id (indShiftDownEquiv B i).toLinearMap
      ((p.negOnePow : ℤ) • (tensorIndShiftEquiv A B r).symm.toLinearMap)

/-- Extend the degree-zero pairing to every right degree by signed boundaries. -/
def tateCup (A B : Rep.{u} ℤ G) (p q r : ℤ) (h : p + q = r) :
    tate A p →ₗ[ℤ] tate B q →ₗ[ℤ] tate (A ⊗ᵣ B) r :=
  fromOrigin (F := CupRow A p) (cupRowZero A p) (cupRowUp A p) (cupRowDown A p) q B r h

/-- The cup product with a degree-zero right factor is the actual tensor pairing. -/
theorem tateCup_zero_right (A B : Rep.{u} ℤ G) (p : ℤ) (h : p + 0 = p) :
    tateCup A B p 0 p h = tensorCupZeroRight A B p := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  rfl

/-- The signed coinduction connecting rule in the original integer-degree indexing. -/
theorem tateCup_coindShift_connecting (A B : Rep.{u} ℤ G) {p q r : ℤ}
    (hq : 0 ≤ q) (h : p + q = r) (x : tate A p) (y : tate (Rep.coindShiftUp B) q) :
    tateCup A B p (q + 1) (r + 1) (by omega) x (coindShiftUpEquiv B q y) =
      p.negOnePow • tensorCoindShiftEquiv A B r
        (tateCup A (Rep.coindShiftUp B) p q r h x y) := by
  subst r
  unfold tateCup
  rw [fromOrigin_up (F := CupRow A p) (cupRowZero A p) (cupRowUp A p) (cupRowDown A p) hq]
  change p.negOnePow • tensorCoindShiftEquiv A B (p + q)
    (tateCup A (Rep.coindShiftUp B) p q (p + q) rfl x
      ((coindShiftUpEquiv B q).symm (coindShiftUpEquiv B q y))) = _
  exact congrArg (fun v => p.negOnePow • tensorCoindShiftEquiv A B (p + q)
    (tateCup A (Rep.coindShiftUp B) p q (p + q) rfl x v))
    ((coindShiftUpEquiv B q).symm_apply_apply y)

private theorem cupBelowZero (A B : Rep.{u} ℤ G) {p q r : ℤ}
    (hq : q < 0) (h : p + q = r) (x : tate A p) (y : tate B q) :
    tateCup A B p q r h x y = p.negOnePow • (tensorIndShiftEquiv A B r).symm
      (tateCup A (Rep.indShiftDown B) p (q + 1) (r + 1) (by omega) x
        (indShiftDownEquiv B q y)) := by
  unfold tateCup
  exact congrArg (fun row : CupRow A p q => row B r h x y)
    (fromOrigin_down (F := CupRow A p) (cupRowZero A p) (cupRowUp A p) (cupRowDown A p) hq)

/-- The signed induction connecting rule in the original integer-degree indexing. -/
theorem tateCup_indShift_connecting (A B : Rep.{u} ℤ G) {p q r : ℤ}
    (hq : q < 0) (h : p + q = r) (x : tate A p) (y : tate B q) :
    tateCup A (Rep.indShiftDown B) p (q + 1) (r + 1) (by omega) x (indShiftDownEquiv B q y) =
      p.negOnePow • tensorIndShiftEquiv A B r (tateCup A B p q r h x y) := by
  let e := tensorIndShiftEquiv A B r
  let z := tateCup A (Rep.indShiftDown B) p (q + 1) (r + 1) (by omega) x
    (indShiftDownEquiv B q y)
  have cancel : e (p.negOnePow • e.symm z) = p.negOnePow • z := by
    simp only [Units.smul_def]
    exact (map_zsmul e.toLinearMap.toAddMonoidHom (p.negOnePow : ℤ) _).trans
      (congrArg ((p.negOnePow : ℤ) • ·) (e.apply_symm_apply z))
  rw [cupBelowZero A B hq h]
  change z = p.negOnePow • e (p.negOnePow • e.symm z)
  rw [cancel, smul_smul, Int.units_mul_self, one_smul]

private theorem tateMap_sign {A B : Rep.{u} ℤ G} (f : A ⟶ B) (n p : ℤ) (x : tate A n) :
    (tateFunctor G n).map f (p.negOnePow • x) = p.negOnePow • (tateFunctor G n).map f x := by
  simp only [Units.smul_def]
  exact map_zsmul ((tateFunctor G n).map f).hom.toAddMonoidHom (p.negOnePow : ℤ) x

/-- Cup products in every bidegree commute with the original equivariant
maps of both coefficients. -/
theorem tateCup_naturality {A B C D : Rep.{u} ℤ G} (f : A ⟶ C) (g : B ⟶ D)
    (p q r : ℤ) (h : p + q = r) (x : tate A p) (y : tate B q) :
    (tateFunctor G r).map (f ⊗ᵣₘ g) (tateCup A B p q r h x y) =
      tateCup C D p q r h ((tateFunctor G p).map f x) ((tateFunctor G q).map g y) := by
  let P (i : ℤ) := ∀ {U V : Rep.{u} ℤ G} (j : U ⟶ V) (d : ℤ) (e : p + i = d) (z : tate U i),
    (tateFunctor G d).map (f ⊗ᵣₘ j) (tateCup A U p i d e x z) =
      tateCup C V p i d e ((tateFunctor G p).map f x) ((tateFunctor G i).map j z)
  suffices all : P q from all g r h y
  refine Int.inductionOn' (motive := P) q 0 ?_ ?_ ?_
  · intro U V j d e z
    have hd : d = p := e.symm.trans (add_zero p)
    cases hd
    rw [tateCup_zero_right, tateCup_zero_right]
    exact tensorCupZeroRight_natural f j p x z
  · intro i hi ih U V j d e z
    obtain rfl : d = p + i + 1 := by omega
    obtain ⟨v, rfl⟩ := (coindShiftUpEquiv U i).surjective z
    rw [coindShiftUpEquiv_naturality_apply,
      tateCup_coindShift_connecting A U (p := p) hi rfl,
      tateCup_coindShift_connecting C V (p := p) hi rfl,
      tateMap_sign, tensorCoindShiftEquiv_naturality,
      ih (Rep.coindShiftUpMap j) (p + i) rfl v]
  · intro i hi ih U V j d e z
    have next : P (i - 1 + 1) := (sub_add_cancel i 1).symm ▸ ih
    have neg : i - 1 < 0 := by omega
    rw [cupBelowZero A U neg e, cupBelowZero C V neg e, tateMap_sign,
      tensorIndShiftEquiv_symm_naturality,
      next (Rep.indShiftDownMap j) (d + 1) (by omega) (indShiftDownEquiv U (i - 1) z),
      indShiftDownEquiv_naturality_apply]

/-- The same cup construction with independently sized groups and coefficient
carriers uses the established native Tate comparisons, and the original tensor. -/
def tateCupIndependent (A B : Rep.{v} ℤ G) (p q r : ℤ) (h : p + q = r) :
    tate A p →ₗ[ℤ] tate B q →ₗ[ℤ] tate (A ⊗ᵣ B) r := by
  let F := Rep.universeLiftFunctor ℤ G
  let eA := tateIsoCommon (F.obj A) p
  let eB := tateIsoCommon (F.obj B) q
  let eT := (tateFunctor (ULift.{v} G) r).mapIso (Rep.universeLiftIntegerTensorIso A B) ≪≫
    tateIsoCommon (F.obj (A ⊗ᵣ B)) r
  exact integerBilinearMapAlong (tateCup (F.obj A) (F.obj B) p q r h)
    eA.inv.hom eB.inv.hom eT.hom.hom

/-- Cup product from trivial integer coefficients, followed by the original
tensor unitor. In degree two this is the map used for a fundamental class. -/
def tateCupTrivialInteger (A : Rep.{v} ℤ G) (p q r : ℤ) (h : p + q = r) (y : tate A q) :
    tate (integralTrivialInteger.{u, v} G) p →ₗ[ℤ] tate A r := by
  let Z := integralTrivialInteger.{u, v} G
  let cup := tateCupIndependent Z A p q r h
  let unit := (tateFunctor G r).map (integerTensorLeftUnitIso A).hom
  let eval : (tate A q →ₗ[ℤ] tate (Z ⊗ᵣ A) r) →+ tate (Z ⊗ᵣ A) r :=
    { toFun := fun f => f y, map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact unit.hom.comp (integerModuleLinearMap (eval.comp cup.toAddMonoidHom))

/-- In degree minus two, cup with the supplied degree-two class starts at the
actual abelianization. The forward map is the positive bar-chain convention. -/
def tateNegTwoCupMap (A : Rep.{v} ℤ G) (y : tate A 2) :
    Additive (Group.Abelianization G) →ₗ[ℤ] tate A 0 :=
  (tateCupTrivialInteger A (-2) 2 0 (by decide) y).comp
    (tateNegTwoUnitAbelianizationEquiv G).symm.toIntLinearEquiv.toLinearMap

/-- On an abelianization generator this is exactly cup product of the original bar chain. -/
theorem tateNegTwoCupMap_of (A : Rep.{v} ℤ G) (y : tate A 2) (g : G) :
    tateNegTwoCupMap A y (Additive.ofMul (Group.Abelianization.of g)) =
      tateCupTrivialInteger A (-2) 2 0 (by decide) y
        (tateNegTwoUnitClass G g : tate (integralTrivialInteger.{u, v} G) (-2)) := by
  have h := tateNegTwoUnitAbelianizationEquiv_class.{u, v} G g
  change tateCupTrivialInteger A (-2) 2 0 (by decide) y
      ((tateNegTwoUnitAbelianizationEquiv G).symm (Additive.ofMul (Group.Abelianization.of g))) = _
  rw [← h, AddEquiv.symm_apply_apply]

/-- Using the negative bar chain instead negates the output of the cup map. -/
theorem tateNegTwoCupMap_neg_of (A : Rep.{v} ℤ G) (y : tate A 2) (g : G) :
    tateNegTwoCupMap A y (-Additive.ofMul (Group.Abelianization.of g)) =
      -tateCupTrivialInteger A (-2) 2 0 (by decide) y
        (tateNegTwoUnitClass G g : tate (integralTrivialInteger.{u, v} G) (-2)) := by
  rw [map_neg, tateNegTwoCupMap_of]

end IntegralGroupCohomology.Universe
