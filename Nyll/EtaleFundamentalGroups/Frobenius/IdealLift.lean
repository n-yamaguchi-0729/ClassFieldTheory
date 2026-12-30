/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.TransportLift
public import Mathlib.RingTheory.Frobenius

/-! # From a geometric Frobenius lift to a congruence in a finite ring extension -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

open CategoryTheory.Limits

attribute [local instance] Ideal.Quotient.field

variable {X : Scheme.{u}} [IsIntegral X]
    {F Ω : Type u} [Field F] [Field Ω] [Algebra F Ω] [IsSepClosure F Ω] [IsSepClosed Ω]
    {p : Spec (.of F) ⟶ X} {σ : Gal(Ω/F)}
    {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {P : Ideal A} [P.IsMaximal] [Finite (A ⧸ P)] {x : Spec (.of (A ⧸ P)) ⟶ X}

local notation "z" => (ξ F Ω ≫ p)
local notation "g" => Spec.map (CommRingCat.ofHom (algebraMap A B))

/-- A generic automorphism inducing arithmetic Frobenius at an interior prime
induces the ordinary arithmetic Frobenius modulo some prime above it, for any
equivariant finite étale model on the open. -/
theorem IsFieldFrobenius.exists_prime_lift
    (h : IsFieldFrobenius z x (fieldSourceAbsoluteGaloisHom F Ω p σ))
    (j : X ⟶ Spec (.of A)) [IsOpenImmersion j]
    (hx : x ≫ j = Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P)))
    [IsFiniteEtale (pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap A B))) j)]
    (d : B →ₐ[A] B) (i : B →+* Ω)
    (hi : Spec.map (CommRingCat.ofHom i) ≫ g = z ≫ j)
    (hs : ∀ b, i (d b) = σ (i b)) :
    ∃ Q : Ideal B, Q.IsPrime ∧ Q.LiesOver P ∧ d.IsArithFrobAt Q := by
  let v := pullback.lift _ _ hi
  let D := Spec.map (CommRingCat.ofHom d.toRingHom)
  have hD : D ≫ g = g := by
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext d.commutes))
  let δ := pullback.map g j g j D (𝟙 _) (𝟙 _) (by rw [hD, Category.comp_id]) (by
      simp only [Category.comp_id, Category.id_comp])
  have hδ : δ ≫ pullback.snd g j = pullback.snd g j := by
      simp only [limit.lift_π, PullbackCone.mk_pt, PullbackCone.mk_π_app, Category.comp_id, δ]
  have hf : δ ≫ pullback.fst g j = pullback.fst g j ≫ D := by
      simp only [limit.lift_π, PullbackCone.mk_pt, PullbackCone.mk_π_app, δ]
  have hv : v ≫ δ = Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ v := by
    apply (cancel_mono (pullback.fst g j)).mp
    rw [Category.assoc, Category.assoc, hf, pullback.lift_fst,
      ← Category.assoc, pullback.lift_fst, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext hs))
  obtain ⟨κ, hκ, aκ, hsep, hclosed, y, hy, he⟩ :=
    h.exists_residue_lift (pullback.snd g j) δ hδ v (pullback.lift_snd _ _ _) hv
  let k := A ⧸ P
  let := Fintype.ofFinite k
  let τ := FiniteField.frobeniusAlgEquivOfAlgebraic k κ
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (y ≫ pullback.fst g j)
  have hb : Spec.map φ ≫ g = Spec.map (CommRingCat.ofHom (algebraMap k κ)) ≫
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk P)) := by
    rw [hφ, Category.assoc, pullback.condition, ← Category.assoc, hy, Category.assoc, hx]
  have ht : Spec.map φ ≫ D = Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ Spec.map φ := by
    rw [hφ, Category.assoc, ← hf, ← Category.assoc, he, Category.assoc]
  rw [← Spec.map_comp, ← Spec.map_comp] at hb ht
  have hh : (RingHom.ker φ.hom).LiesOver P := by
    constructor
    ext a
    change a ∈ P ↔ φ.hom (algebraMap A B a) = 0
    have h₁ : φ.hom (algebraMap A B a) = algebraMap k κ (Ideal.Quotient.mk P a) :=
      RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective hb)) a
    rw [h₁, map_eq_zero_iff _ (algebraMap k κ).injective, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨RingHom.ker φ.hom, RingHom.ker_isPrime _, hh, ?_⟩
  intro b
  have h₂ : φ.hom (d b) = φ.hom b ^ Fintype.card k :=
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective ht)) b
  rw [← hh.over, Nat.card_eq_fintype_card, RingHom.mem_ker, map_sub, map_pow]
  exact sub_eq_zero.mpr h₂

end AlgebraicGeometry.FiniteEtale
