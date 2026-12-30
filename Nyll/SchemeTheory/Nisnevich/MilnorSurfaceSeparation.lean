/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceBoundaryPairing
public import Nyll.SchemeTheory.Divisors.Basic

/-! # Separating exceptional points of two functions on the boundary

A modulus on a Jacobson surface has only finitely many nonclosed points.
One can mark each of them by a closed specialization away from a given
closed point. This lets us impose generic conditions by approximation at
closed points only. The sum formula then kills symbols with disjoint
exceptional loci off the given point. -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory Topology TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor RingMilnor.Surface

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- Nonclosed points in the support of the modulus. -/
def boundaryGenerics : Set X := {η | η ∈ I.support ∧ η ∉ closedPoints X}

theorem boundaryGenerics_finite [IsIntegral X] [IsNoetherian X]
    (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞))
    (hi : genericPoint X ∉ I.support) : (boundaryGenerics I).Finite :=
  finite_nonclosedPoints_of_isClosed_of_ne_univ hd I.support.isClosed
    (fun h => hi (h.ge (Set.mem_univ _)))

theorem exists_boundary_marks [JacobsonSpace X] (hf : (boundaryGenerics I).Finite)
    (x : Boundary I) :
    ∃ s : Set (Boundary I), s.Finite ∧
      ∀ η ∈ boundaryGenerics I, ∃ y ∈ s, y ≠ x ∧ η ⤳ y.val.val := by
  have chooseMark (η : boundaryGenerics I) :
      ∃ y : Boundary I, y ≠ x ∧ η.val ⤳ y.val.val := by
    have hc : IsClosed ({x.val.val} : Set X) := x.val.property
    have hne : (closure ({η.val} : Set X) ∩ ({x.val.val} : Set X)ᶜ).Nonempty := by
      refine ⟨η.val, subset_closure rfl, fun he => η.property.2 ?_⟩
      exact (show η.val = x.val.val from he).symm ▸ hc
    obtain ⟨y, ⟨hy, hyx⟩, hyc⟩ := nonempty_inter_closedPoints hne
      (isClosed_closure.isLocallyClosed.inter hc.isOpen_compl.isLocallyClosed)
    have he := specializes_iff_mem_closure.mpr hy
    exact ⟨⟨⟨y, hyc⟩, he.mem_closed I.support.isClosed η.property.1⟩,
      fun h => hyx (congrArg (fun z : Boundary I => z.val.val) h), he⟩
  choose y hy he using chooseMark
  let : Finite (boundaryGenerics I) := hf
  exact ⟨Set.range y, Set.finite_range _, fun η h =>
    ⟨_, Set.mem_range_self ⟨η, h⟩, hy _, he _⟩⟩

variable [IsIntegral X]

local notation "F" => X.functionField

/-- Rational functions invertible along the nonclosed points of the modulus. -/
def GenericallyRegular (v : X.functionFieldˣ) : Prop :=
  ∀ η ∈ I.support, η ∉ closedPoints X → v ∈ regularUnits η

theorem GenericallyPrincipal.regular {u : X.functionFieldˣ} (hu : GenericallyPrincipal I u) :
    GenericallyRegular I u := fun η hη hn => DVR.principal_mono _ le_top (hu η hη hn)

theorem isOpen_regularUnits (v : X.functionFieldˣ) : IsOpen {x : X | v ∈ regularUnits x} := by
  simpa only [principalAt, IdealSheafData.stalkIdeal_top] using
    isOpen_principalAt (⊤ : X.IdealSheafData) v

variable [IsNoetherian X]

theorem GenericallyRegular.finite_exceptions {v : X.functionFieldˣ} (hv : GenericallyRegular I v) :
    {x : X | x ∈ I.support ∧ v ∉ regularUnits x}.Finite := by
  apply finite_of_isClosed_of_subset_closedPoints
    (I.support.isClosed.inter (isOpen_regularUnits v).isClosed_compl)
  exact fun x hx => by
    by_contra h
    exact hx.2 (hv x hx.1 h)

theorem exists_separating_set [JacobsonSpace X] (hf : (boundaryGenerics I).Finite)
    (x : Boundary I) {u a b : X.functionFieldˣ} (hu : GenericallyPrincipal I u)
    (ha : GenericallyRegular I a) (hb : GenericallyRegular I b) :
    ∃ s : Set (Boundary I), s.Finite ∧ x ∈ s ∧
      (∀ η ∈ boundaryGenerics I, ∃ y ∈ s, y ≠ x ∧ η ⤳ y.val.val) ∧
      ∀ y ∉ s, u ∈ principalAt I y.val.val ∧ a ∈ regularUnits y.val.val ∧
        b ∈ regularUnits y.val.val := by
  obtain ⟨s, hs, hη⟩ := exists_boundary_marks I hf x
  let g := fun y : Boundary I => y.val.val
  have hg : Function.Injective g := Subtype.val_injective.comp Subtype.val_injective
  have ht := (hs.insert x).union (((hu.finite_exceptions I).union
    ((ha.finite_exceptions I).union (hb.finite_exceptions I))).preimage hg.injOn)
  refine ⟨_, ht, Or.inl (Set.mem_insert x s), ?_, ?_⟩
  · intro η h
    obtain ⟨y, hy, hyx, he⟩ := hη η h
    exact ⟨y, Or.inl (Set.mem_insert_of_mem _ hy), hyx, he⟩
  · intro y hy
    exact ⟨Classical.byContradiction (fun h => hy (Or.inr (Or.inl ⟨y.property, h⟩))),
      Classical.byContradiction (fun h => hy (Or.inr (Or.inr (Or.inl ⟨y.property, h⟩)))),
      Classical.byContradiction (fun h => hy (Or.inr (Or.inr (Or.inr ⟨y.property, h⟩))))⟩

variable [IsNormal X] {A : Type v} [AddCommGroup A] (χ : SurfaceCharacters I A)
    (hχ : HasSurfaceModulus I χ) (hX : HasCommonAffine X)
    (hd : ∀ x : Boundary I, coheight x.val.val = 2)
    (hr : ∀ u v, ∑ᶠ x, surfaceCharacter I χ x (fieldPair u v) = 0)

include hχ hX hd hr in
theorem surfaceCharacter_separated (x : Boundary I) {u v : X.functionFieldˣ}
    (hu : GenericallyPrincipal I u)
    (hs : ∀ y : Boundary I, y ≠ x → u ∈ principalAt I y.val.val ∨ v ∈ regularUnits y.val.val) :
    surfaceCharacter I χ x (fieldPair u v) = 0 := by
  have h := hr u v
  rw [finsum_eq_single _ x] at h
  · exact h
  · intro y hy
    rcases hs y hy with h | h
    · exact surfaceCharacter_principal I χ hχ y h v
    · exact surfaceCharacter_regularUnits I χ hχ hX hd hr y hu h

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
