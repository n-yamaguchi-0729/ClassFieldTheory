/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.FamilyTangents
public import Nyll.SchemeTheory.RingTheory.CurveCovers.PointDerivation

/-! # The infinitesimal variation commutes with evaluation at a marking -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

variable {k I κ : Type*} [Field k] {S : I → Type*} [∀ i, CommRing (S i)]
  [∀ i, Algebra k (S i)]
variable {e : ∀ i, Module.Basis κ k (S i)} {R : Subalgebra k (I → k)}
  {C : Subalgebra k (∀ i, S i)} {H : IsFrame e R C}
variable {A : Type*} [CommRing A] [Algebra k A] [∀ i, Algebra A (S i)]
  [∀ i, IsScalarTower k A (S i)]

variable {h : HasBase A C} {i : I} {d : R →ₗ[k] k}

/-- A marking on each member of the family, above the same base point. -/
def FixedMark (A : Type*) [CommRing A] [∀ i, Algebra A (S i)]
    (m : ∀ i, S i →ₐ[k] k) : Prop :=
  ∀ a : A, ∃ c : k, ∀ i, m i (algebraMap A (S i) a) = c

/-- The evaluation function of a section at a simultaneous marking. -/
def values (m : ∀ i, S i →ₐ[k] k) (C : Subalgebra k (∀ i, S i)) : C →ₐ[k] (I → k) :=
  AlgHom.pi fun i ↦ (m i).comp (special C i)

include H in
/-- It suffices to include the evaluations of the basis in the parameter ring. -/
lemma IsFrame.values_mem {m : ∀ i, S i →ₐ[k] k} (hm : ∀ j, (fun i ↦ m i (e i j)) ∈ R)
    (x : C) : values m C x ∈ R := by
  induction x using H.induction with
  | hz => rw [map_zero]; exact R.zero_mem
  | hm r j =>
    rw [map_mul]
    have he : values m C (H.params r) = r.val := by
      funext a
      change m a (algebraMap k (S a) (r.val a)) = _
      simp only [AlgHom.commutes, algebraMap_self, RingHom.id_apply]
    rw [he]
    exact R.mul_mem r.property (hm j)
  | ha _ _ hx hy => rw [map_add]; exact R.add_mem hx hy
  | hs _ _ hx => rw [map_smul]; exact R.toSubmodule.smul_mem _ hx

/-- As long as the image in the fixed base does not move, differentiating
before or after evaluation gives the same answer. -/
theorem RelativeTangent.at_mark [FormallyUnramified A (S i)] (D : RelativeTangent H h i d)
    (hd : PointLeibniz (point R i) d)
    {m : ∀ i, S i →ₐ[k] k} (hm : FixedMark A m) (he : ∀ x, values m C x ∈ R)
    (x : C) (r : R) (hr : r.val = values m C x) : m i (D.D x) = d r := by
  let f := (values m C).codRestrict R he
  have hD := D.leibniz.map (m i)
  have hE : PointLeibniz ((m i).comp (special C i)) (d.comp f.toLinearMap) := by
    intro a b
    rw [LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, hd]
    rfl
  have hb (a : A) :
      (m i).toLinearMap (D.D (h.inc a)) = d (f (h.inc a)) := by
    obtain ⟨c, hc⟩ := hm a
    have he' : f (h.inc a) = algebraMap k R c := Subtype.ext (funext hc)
    rw [D.base, map_zero, he', hd.scalar]
  have hp (s : R) :
      (m i).toLinearMap (D.D (H.params s)) = d (f (H.params s)) := by
    have he' : f (H.params s) = s := by
      apply Subtype.ext
      funext a
      change m a (algebraMap k (S a) (s.val a)) = _
      simp only [AlgHom.commutes, algebraMap_self, RingHom.id_apply]
    rw [D.param, he', AlgHom.toLinearMap_apply, AlgHom.commutes, Algebra.algebraMap_self_apply]
  have heq := H.tangent_ext h i (m i) hD hE hb hp
  rw [show r = f x from Subtype.ext hr]
  exact LinearMap.congr_fun heq x

end Algebra.CurveCovers
