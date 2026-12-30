/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.FieldPoint
public import Nyll.SchemeTheory.Cycles.Zero.Composition
public import Nyll.SchemeTheory.Cycles.Zero.Spectrum

/-! # A field-point criterion for a Chow isomorphism -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.ChowZero

variable {k : Type u} [Field k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p] (q : Y ⟶ Spec (.of k)) [IsProper q]
    (f : X ⟶ Y) (s : Y ⟶ X) [IsProper f] [IsProper s]
    (hf : f ≫ q = p)

/-- To prove that a retraction is an isomorphism on Chow groups, check
that every closed point is equivalent to its projection onto the section.
Field-valued points avoid the need for rationality of the closed points. -/
theorem push_bijective_of_fieldPoint
    (he : let := LocallyOfFiniteType.jacobsonSpace p
          ∀ (E : Type u) [Field E] (x : Spec (.of E) ⟶ X) [IsProper x],
            classOf p (ZeroCycle.fieldPoint x) =
              classOf p (ZeroCycle.fieldPoint ((x ≫ f) ≫ s)))
    (hs : s ≫ f = 𝟙 Y) : Function.Bijective (push p q f hf) := by
  have := LocallyOfFiniteType.jacobsonSpace p
  have := LocallyOfFiniteType.jacobsonSpace q
  have hs' : s ≫ p = q := by rw [← hf, ← Category.assoc, hs, Category.id_comp]
  refine ⟨?_, (push_rightInverse p q f s hf hs).surjective⟩
  have h : (push q p s hs').comp (push p q f hf) = AddMonoidHom.id _ := by
    apply hom_ext
    intro a
    have : IsClosedImmersion (X.fromSpecResidueField a.val) :=
      isClosed_singleton_iff_isClosedImmersion.mp a.property
    have ha := he (X.residueField a.val) (X.fromSpecResidueField a.val)
    rw [ZeroCycle.fieldPoint_comp, ZeroCycle.fieldPoint_comp,
      ZeroCycle.fieldPoint_fromSpecResidueField] at ha
    rw [AddMonoidHom.comp_apply, push_classOf, push_classOf]
    exact ha.symm
  exact Function.LeftInverse.injective (g := push q p s hs') fun a ↦ DFunLike.congr_fun h a

/-- A scheme with a rational point to which every field-valued point
is equivalent has degree isomorphic to the integers. -/
theorem degree_bijective_of_fieldPoint (u : Spec (.of k) ⟶ X) [IsProper u]
    (hu : u ≫ p = 𝟙 _)
    (he : let := LocallyOfFiniteType.jacobsonSpace p
          ∀ (E : Type u) [Field E] (x : Spec (.of E) ⟶ X) [IsProper x],
            classOf p (ZeroCycle.fieldPoint x) =
              classOf p (ZeroCycle.fieldPoint ((x ≫ p) ≫ u))) :
    Function.Bijective (degree p) := by
  have hb := push_bijective_of_fieldPoint p (𝟙 _) p u (Category.comp_id p) he hu
  have hd : degree p = (degree (𝟙 _)).comp (push p (𝟙 _) p (Category.comp_id p)) :=
    AddMonoidHom.ext fun a ↦ (degree_push p (𝟙 _) p (Category.comp_id p) a).symm
  rw [hd]
  exact (degree_bijective_spec k).comp hb

end AlgebraicGeometry.ChowZero
