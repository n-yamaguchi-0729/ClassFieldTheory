/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Descent.TwistSquare

/-! # Twisting an affine scheme with a fixed rational point -/

public section

universe u

open CategoryTheory FiniteField

namespace AlgebraicGeometry.SemilinearDescent

variable {E : Type u} [Field E] [Fintype E] (L : Type u) [Field L] [Finite L] [Algebra E L]
    {R A : Type u} [CommRing R] [CommRing A]

local notation "F" => frobeniusAlgEquivOfAlgebraic E L

private theorem exists_periodic_action [Algebra E A]
    (s : Spec (.of A) ⟶ Spec (.of A)) [IsIso s]
    (he : s ≫ Spec.algebraMap E A = Spec.algebraMap E A)
    (hs : End.of s ^ Module.finrank E L = 1) :
    ∃ d : Gal(L/E) →* (A ≃ₐ[E] A), Spec.map (CommRingCat.ofHom (d F).toRingHom) = s := by
  let g := (Spec.preimage s).hom
  have hg : Spec.map (CommRingCat.ofHom g) = s := Spec.map_preimage s
  have hi : IsIso (Spec.preimage s) := by
    exact ⟨Spec.preimage (inv s), by apply Spec.map_injective; simp,
      by apply Spec.map_injective; simp only [Spec.map_comp, Spec.map_preimage, IsIso.hom_inv_id,
          Spec.map_id]⟩
  let t : A →ₐ[E] A :=
    { g with
      commutes' := fun e ↦ by
        have h : CommRingCat.ofHom (algebraMap E A) ≫ Spec.preimage s =
            CommRingCat.ofHom (algebraMap E A) := by
          apply Spec.map_injective
          rw [Spec.map_comp, Spec.map_preimage]
          exact he
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) e }
  let σ := AlgEquiv.ofBijective t (ConcreteCategory.bijective_of_isIso (Spec.preimage s))
  have hp (n : ℕ) : Spec.map (CommRingCat.ofHom (σ ^ n).toRingHom) =
      (End.of s ^ n).asHom := by
    induction n with
    | zero => rw [pow_zero, pow_zero]; exact Spec.map_id _
    | succ n ih =>
      rw [pow_succ', pow_succ]
      change Spec.map (CommRingCat.ofHom (σ ^ n).toRingHom ≫ CommRingCat.ofHom g) =
        s ≫ (End.of s ^ n).asHom
      rw [Spec.map_comp, ih, hg]
  have hσ : σ ^ Module.finrank E L = 1 := by
    have h := hp (Module.finrank E L)
    rw [hs] at h
    have heq : CommRingCat.ofHom (σ ^ Module.finrank E L).toRingHom = 𝟙 _ :=
      Spec.map_injective (h.trans (Spec.map_id _).symm)
    exact AlgEquiv.ext fun a ↦ DFunLike.congr_fun (congrArg CommRingCat.Hom.hom heq) a
  obtain ⟨d, hd⟩ := exists_frobenius_action E L σ hσ
  exact ⟨d, by rw [hd]; exact hg⟩

private theorem nonempty_twist_of_spec (p : Spec (.of A) ⟶ Spec (.of E))
    (j : Spec (.of A) ⟶ Spec (.of R)) (s : Spec (.of A) ⟶ Spec (.of A)) [IsIso s]
    (x : Spec (.of E) ⟶ Spec (.of A)) (he : s ≫ p = p) (hj : s ≫ j = j)
    (hx : x ≫ p = 𝟙 _) (hsx : x ≫ s = x) (hs : End.of s ^ Module.finrank E L = 1) :
    Nonempty (Twist L p j s x) := by
  let := (Spec.preimage p).hom.toAlgebra
  have hp : Spec.algebraMap E A = p := Spec.map_preimage p
  obtain ⟨d, hd⟩ := exists_periodic_action L (E := E) s (by rwa [hp]) hs
  let e : A →ₐ[E] E :=
    { (Spec.preimage x).hom with
      commutes' := fun a ↦ by
        have h : Spec.preimage p ≫ Spec.preimage x = 𝟙 _ := by
          apply Spec.map_injective
          simpa using hx
        exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) a }
  have h : Nonempty (Twist L (Spec.algebraMap E A) (Spec.map (Spec.preimage j))
      (Spec.map (CommRingCat.ofHom (d F).toRingHom)) (Spec.map (Spec.preimage x))) := by
    apply nonempty_twist_spec d (Spec.preimage j).hom _ e
    · intro a
      have h' : Spec.preimage x = CommRingCat.ofHom (d F).toRingHom ≫ Spec.preimage x := by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_preimage, hd, hsx]
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h'.symm) a
    · intro a
      have h' : Spec.preimage j ≫ CommRingCat.ofHom (d F).toRingHom = Spec.preimage j := by
        apply Spec.map_injective
        rw [Spec.map_comp, Spec.map_preimage, hd, hj]
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h') a
  rwa [hp, hd, Spec.map_preimage, Spec.map_preimage] at h

variable {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]

/-- A simultaneous twist of a morphism and of a fixed point, over any
splitting field of degree divisible by the order of the automorphism. -/
theorem nonempty_twist (p : Y ⟶ Spec (.of E)) (j : Y ⟶ X) (s : Y ⟶ Y) [IsIso s]
    (x : Spec (.of E) ⟶ Y) (he : s ≫ p = p) (hj : s ≫ j = j)
    (hx : x ≫ p = 𝟙 _) (hsx : x ≫ s = x) (hs : End.of s ^ Module.finrank E L = 1) :
    Nonempty (Twist L p j s x) := by
  let e := Y.isoSpec
  let f := X.isoSpec
  let t := e.inv ≫ s ≫ e.hom
  have : IsIso t := by unfold t; infer_instance
  have ht (n : ℕ) : (End.of t ^ n).asHom = e.inv ≫ (End.of s ^ n).asHom ≫ e.hom := by
    induction n with
    | zero => simp only [pow_zero, End.one_asHom, Category.id_comp, Iso.inv_hom_id]
    | succ n ih =>
      rw [pow_succ, pow_succ]
      change t ≫ (End.of t ^ n).asHom = e.inv ≫ (s ≫ (End.of s ^ n).asHom) ≫ e.hom
      simp only [t, ih, Category.assoc, Iso.hom_inv_id_assoc]
  have hp : End.of t ^ Module.finrank E L = 1 := by
    apply End.ext
    rw [ht, hs]
    simp only [End.one_asHom, Category.id_comp, Iso.inv_hom_id]
  obtain ⟨D⟩ := nonempty_twist_of_spec L (e.inv ≫ p) (e.inv ≫ j ≫ f.hom) t (x ≫ e.hom)
    (by simp only [Category.assoc, Iso.hom_inv_id_assoc, he,
        t]) (by simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hj,
        t]) (by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, hx])
    (by simp only [Category.assoc, Iso.hom_inv_id_assoc, reassoc_of% hsx, t]) hp
  refine ⟨⟨D.T, D.C, D.q, D.i ≫ f.inv, D.r, D.a ≫ e.inv, D.b, D.h, D.y,
    ?_, D.tgt, ?_, D.frob, ?_, D.inv, D.rational, ?_⟩⟩
  · exact D.src.of_iso (Iso.refl _) (Iso.refl _) e.symm (Iso.refl _)
      (by simp only [Iso.refl_hom, Category.comp_id,
          Category.id_comp]) (by simp only [Iso.symm_hom, Iso.refl_hom,
          Category.id_comp]) (by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]) (by
          simp only [Iso.refl_hom, Category.comp_id, Iso.symm_hom])
  · rw [← Category.assoc D.b, ← D.over]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · rw [← Category.assoc D.h, D.act]
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id, t]
  · rw [← Category.assoc D.y, D.image]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

end AlgebraicGeometry.SemilinearDescent
