/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Descent.FrobeniusTwist
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.Algebra.Ring.Action.End

/-! # Realizing periodic affine automorphisms by finite-field Galois groups -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory FiniteField

namespace AlgebraicGeometry.SemilinearDescent

/-- Action of ring automorphisms on an affine spectrum. -/
def specAction {G : Type*} [Group G] (S : Type u) [CommRing S] [MulSemiringAction G S]
    (g : G) : Spec (.of S) ⟶ Spec (.of S) :=
  Spec.map (CommRingCat.ofHom (MulSemiringAction.toRingHom G S g))

theorem specAction_one {G : Type*} [Group G] (S : Type u) [CommRing S]
    [MulSemiringAction G S] : specAction S (1 : G) = 𝟙 _ := by
  unfold specAction
  rw [← Spec.map_id]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun r ↦ one_smul G r)

theorem specAction_mul {G : Type*} [Group G] (S : Type u) [CommRing S]
    [MulSemiringAction G S] (g h : G) :
    specAction S (g * h) = specAction S g ≫ specAction S h := by
  unfold specAction
  rw [← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun r ↦ mul_smul g h r)

theorem specAction_pow {G : Type*} [Group G] (S : Type u) [CommRing S]
    [MulSemiringAction G S] (g : G) (n : ℕ) :
    specAction S (g ^ n) = (End.of (specAction S g) ^ n).asHom := by
  induction n with
  | zero => rw [pow_zero, pow_zero, specAction_one]; rfl
  | succ n ih => rw [pow_succ', pow_succ, specAction_mul, ih]; rfl

variable {E L : Type u} [Field E] [Fintype E] [Field L] [Finite L] [Algebra E L]
    {Y : Scheme.{u}} [IsAffine Y]

local notation "F" => frobeniusAlgEquivOfAlgebraic E L

omit [IsAffine Y] in
/-- The periodic automorphism need not be linear over the residue
field. The chosen cyclic group acts on the integral coordinate ring. -/
theorem exists_section_action (s : Y ⟶ Y) [IsIso s]
    (hs : End.of s ^ Module.finrank E L = 1) :
    ∃ d : Gal(L/E) →* RingAut Γ(Y, ⊤), (d F).toRingHom = s.appTop.hom := by
  let σ : RingAut Γ(Y, ⊤) := (Scheme.Γ.mapIso (asIso s).op).commRingCatIsoToRingEquiv
  have hp (n : ℕ) (r : Γ(Y, ⊤)) :
      (σ ^ n) r = (End.of s ^ n).asHom.appTop r := by
    induction n with
    | zero => rw [pow_zero, pow_zero]; rfl
    | succ n ih =>
      rw [pow_succ', pow_succ, RingAut.mul_apply, ih, End.mul_asHom,
        Scheme.Hom.comp_appTop]
      rfl
  have hσ : σ ^ Module.finrank E L = 1 := by
    apply RingEquiv.ext
    intro r
    rw [hp, hs]
    rfl
  obtain ⟨d, hd⟩ := exists_frobenius_action E L σ hσ
  exact ⟨d, by rw [hd]; rfl⟩

/-- Invariance at the fixed point holds for the whole group. -/
theorem section_action_fixed {s : Y ⟶ Y} (x : Spec (.of E) ⟶ Y) (hx : x ≫ s = x)
    (d : Gal(L/E) →* RingAut Γ(Y, ⊤)) (hd : (d F).toRingHom = s.appTop.hom)
    (g : Gal(L/E)) (r : Γ(Y, ⊤)) :
    (Spec.preimage (x ≫ Y.isoSpec.hom)).hom (d g r) =
      (Spec.preimage (x ≫ Y.isoSpec.hom)).hom r := by
  let a := Spec.preimage (x ≫ Y.isoSpec.hom)
  have ha : s.appTop ≫ a = a := by
    apply Spec.map_injective
    unfold a
    rw [Spec.map_comp, Spec.map_preimage, Category.assoc, Scheme.isoSpec_hom_naturality,
      ← Category.assoc, hx]
  obtain ⟨n, rfl⟩ := (bijective_frobeniusAlgEquivOfAlgebraic_pow E L).surjective g
  rw [map_pow]
  suffices ∀ k : ℕ, a.hom ((d F ^ k) r) = a.hom r from this n.val
  intro k
  induction k with
  | zero => rw [pow_zero]; rfl
  | succ k ih =>
    rw [pow_succ', RingAut.mul_apply, ← ih]
    change a.hom ((d F).toRingHom _) = _
    rw [hd]
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom ha) _

end AlgebraicGeometry.SemilinearDescent
