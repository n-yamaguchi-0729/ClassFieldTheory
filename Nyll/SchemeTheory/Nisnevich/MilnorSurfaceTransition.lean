/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceExtension
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePresentation

/-! # Interior sums under a change of modulus

Relaxation can make new points available. The map on interior terms
keeps the old entries and gives zero at the new ones. -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits TopologicalSpace Order
open scoped DirectSum

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

section Family

variable {ι : Type u} (A : ι → Type v) [∀ i, AddCommGroup (A i)]
    (P : ι → Prop)

/-- Add missing components with value zero. -/
def extendAll : (⨁ i : Subtype P, A i.val) →+ ⨁ i, A i :=
  let e : ι ≃ {_i : ι // True} := ⟨fun i => ⟨i, trivial⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩
  (DirectSum.equivCongrLeft (β := A) e).symm.toAddMonoidHom.comp
    (extendSum A (P := P) (Q := fun _ => True) (fun _ _ => trivial))

theorem extendAll_apply (a : ⨁ i : Subtype P, A i.val) (i : ι) (hp : P i) :
    extendAll A P a i = a ⟨i, hp⟩ :=
  extendSum_apply A (P := P) (Q := fun _ => True) (fun _ _ => trivial) a ⟨i, trivial⟩ hp

theorem extendAll_apply_zero (a : ⨁ i : Subtype P, A i.val) (i : ι) (hp : ¬ P i) :
    extendAll A P a i = 0 :=
  extendSum_apply_zero A (P := P) (Q := fun _ => True) (fun _ _ => trivial) a ⟨i, trivial⟩ hp

theorem extendAll_injective : Function.Injective (extendAll A P) := by
  intro a b hab
  apply DirectSum.ext
  intro i
  have e := extendAll_apply A P a i.val i.property
  rw [hab, extendAll_apply _ _ _ _ i.property] at e
  exact e.symm

theorem extendAll_extendSum {Q : ι → Prop} (h : ∀ i, P i → Q i) (a : ⨁ i : Subtype P, A i.val) :
    extendAll A Q (extendSum A h a) = extendAll A P a := by
  apply DirectSum.ext
  intro i
  by_cases hq : Q i
  · rw [extendAll_apply _ _ _ _ hq]
    by_cases hp : P i
    · rw [extendAll_apply _ _ _ _ hp]
      exact extendSum_apply A h a ⟨i, hq⟩ hp
    · rw [extendAll_apply_zero _ _ _ _ hp]
      exact extendSum_apply_zero A h a ⟨i, hq⟩ hp
  · rw [extendAll_apply_zero _ _ _ _ hq, extendAll_apply_zero _ _ _ _ (fun hp => hq (h _ hp))]

end Family

open RingMilnor

variable {X : Scheme.{u}} {I J : X.IdealSheafData} (i : I ≤ J) (n : ℕ)

/-- Relax the modulus on an interior family. -/
def relaxInterior : InteriorTerms I n →+ InteriorTerms J n :=
  extendSum (fun x : closedPoints X => K (X.residueField x.val) n)
    (fun _ hx h => hx (IdealSheafData.support_antitone i h))

theorem relaxInterior_apply (b : InteriorTerms I n) (x : Interior J) (hx : x.val.val ∉ I.support) :
    relaxInterior i n b x = b ⟨x.val, hx⟩ :=
  extendSum_apply _ _ _ _ hx

theorem relaxInterior_apply_zero (b : InteriorTerms I n) (x : Interior J)
    (hx : x.val.val ∈ I.support) : relaxInterior i n b x = 0 :=
  extendSum_apply_zero _ _ _ _ (not_not.mpr hx)

/-- Forget the modulus on an interior family. -/
def includeInterior (I : X.IdealSheafData) :
    InteriorTerms I n →+ ⨁ x : closedPoints X, K (X.residueField x.val) n :=
  extendAll (fun x : closedPoints X => K (X.residueField x.val) n) (fun x => x.val ∉ I.support)

theorem includeInterior_apply (b : InteriorTerms I n) (x : closedPoints X)
    (hx : x.val ∉ I.support) : includeInterior n I b x = b ⟨x, hx⟩ :=
  extendAll_apply (fun y : closedPoints X => K (X.residueField y.val) n)
    (fun y => y.val ∉ I.support) b x hx

theorem includeInterior_apply_zero (b : InteriorTerms I n) (x : closedPoints X)
    (hx : x.val ∈ I.support) : includeInterior n I b x = 0 :=
  extendAll_apply_zero (fun y : closedPoints X => K (X.residueField y.val) n)
    (fun y => y.val ∉ I.support) b x (not_not.mpr hx)

theorem includeInterior_relax (b : InteriorTerms I n) :
    includeInterior n J (relaxInterior i n b) = includeInterior n I b :=
  extendAll_extendSum _ _ _ _

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
