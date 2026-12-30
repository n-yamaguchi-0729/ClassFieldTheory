/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Models.ZeroCycles.IntrinsicPush
public import Nyll.SchemeTheory.Cycles.Zero.DegreeZero
public import Nyll.SchemeTheory.Cycles.Zero.FiniteFieldExtension

/-! # Proper pushforward on degree-zero classes over different finite fields -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory

namespace AlgebraicGeometry.ChowZero

variable {k K : Type u} [Field k] [Finite k] [Field K] [Finite K] [Algebra k K]
    {X Y : Scheme.{u}} (q : Y ⟶ Spec (.of K)) [IsProper q] (p : X ⟶ Spec (.of k))
    [IsProper p] (f : Y ⟶ X) [IsProper f]
    (h : f ≫ p = q ≫ Spec.map (CommRingCat.ofHom (algebraMap k K)))

include h in
/-- For any proper morphism lying over a finite extension, the degree of
the pushforward is the old degree times the degree of the extension. -/
theorem degree_intrinsicPush (a : ChowZero q) :
    degree p (intrinsicPush q p f a) = Module.finrank k K • degree q a := by
  have := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨a, rfl⟩ := classOf_surjective q a
  rw [intrinsicPush_classOf, degree_classOf, degree_classOf, ← AddMonoidHom.comp_apply,
    ZeroCycle.degree_push, h, ZeroCycle.degree_comp_specMap, AddMonoidHom.smul_apply]

/-- Proper pushforward on degree-zero classes over a finite extension. -/
def intrinsicPushZero : (degree q).ker →+ (degree p).ker :=
  ((intrinsicPush q p f).comp (degree q).ker.subtype).codRestrict _ fun a ↦ by
    change degree p (intrinsicPush q p f a.val) = 0
    rw [degree_intrinsicPush q p f h, show degree q a.val = 0 from a.property, smul_zero]

/-- The value of the restricted map is the original intrinsic pushforward. -/
theorem intrinsicPushZero_val (a : (degree q).ker) :
    (intrinsicPushZero q p f h a).val = intrinsicPush q p f a.val := rfl

/-- A proper morphism over the larger field can be pushed forward before
applying the relative norm. -/
theorem intrinsicPushZero_comp_pushZero {Z : Scheme.{u}} (j : Z ⟶ Y) [IsProper j] :
    intrinsicPushZero (j ≫ q) p (j ≫ f) (by rw [Category.assoc, h, Category.assoc]) =
      (intrinsicPushZero q p f h).comp (pushZero (j ≫ q) q j rfl) := by
  apply AddMonoidHom.ext
  intro a
  apply Subtype.ext
  rw [AddMonoidHom.comp_apply, intrinsicPushZero_val, intrinsicPushZero_val,
    pushZero_val, intrinsicPush_comp q p f, AddMonoidHom.comp_apply,
    intrinsicPush_eq_push q j (j ≫ q) rfl]

/-- Once all degree-zero classes lift and the source has cycles of every
degree, divisibility by the extension degree is the only obstruction to lifting. -/
theorem mem_range_intrinsicPush_iff_dvd_degree
    (hs : Function.Surjective (intrinsicPushZero q p f h))
    (hq : Function.Surjective (degree q)) (a : ChowZero p) :
    a ∈ (intrinsicPush q p f).range ↔ (Module.finrank k K : ℤ) ∣ degree p a := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨degree q b, by rw [degree_intrinsicPush q p f h, nsmul_eq_mul]⟩
  · rintro ⟨d, hd⟩
    obtain ⟨b, hb⟩ := hq d
    have hz : degree p (a - intrinsicPush q p f b) = 0 := by
      rw [map_sub, degree_intrinsicPush q p f h, nsmul_eq_mul, hb, hd, sub_self]
    obtain ⟨c, hc⟩ := hs ⟨a - intrinsicPush q p f b, hz⟩
    have he : intrinsicPush q p f c.val = a - intrinsicPush q p f b := congrArg Subtype.val hc
    exact ⟨c.val + b, by rw [map_add, he, sub_add_cancel]⟩

end AlgebraicGeometry.ChowZero
