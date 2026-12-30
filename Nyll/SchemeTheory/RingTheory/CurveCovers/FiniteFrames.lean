/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.RigidFamily
public import Nyll.SchemeTheory.RingTheory.CurveCovers.SameTable
public import Mathlib.RingTheory.FiniteType

/-! # Finiteness for a fixed set of weights and markings -/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial

variable {k I ι : Type*} [Field k] {S : I → Type*} [∀ i, CommRing (S i)]
  [∀ i, Algebra k (S i)] [∀ i, Algebra k[X] (S i)] [∀ i, IsScalarTower k k[X] (S i)]
variable {T : I → Type*} [∀ i, CommRing (T i)] [∀ i, Algebra k (T i)]
  [∀ i, Algebra k[X] (T i)] [∀ i, IsScalarTower k k[X] (T i)]
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, Algebra k (F i)]
  {P : ∀ i, AffinePair k (S i) (T i) (F i)}
  {b : ∀ i, (P i).SplitBasis ι}
variable {A : Type*} [CommRing A] [Algebra k A] [Algebra k[X] A]
  [∀ i, Algebra A (S i)] [∀ i, IsScalarTower k A (S i)] [∀ i, IsScalarTower k[X] A (S i)]
variable {B : Type*} [CommRing B] [Algebra k B] [Algebra k[X] B]
  [∀ i, Algebra B (T i)] [∀ i, IsScalarTower k B (T i)] [∀ i, IsScalarTower k[X] B (T i)]
variable {J : Type*} {m : J → ∀ i, S i →ₐ[k] k}

/-- A family of pairwise non-isomorphic algebras with bounded charts,
common weights and common normalizations has only finitely many members.
The base changes on the two charts are not required to be Galois. -/
theorem finite_frames [Finite ι] [Finite J] [∀ i, FormallyEtale A (S i)]
    [∀ i, FormallySmooth B (T i)]
    {s : Set A} {t : Set B} (hfs : s.Finite) (hft : t.Finite)
    (hs : Submodule.span k[X] s = ⊤) (ht : Submodule.span k[X] t = ⊤)
    (h₀ : BoundedTable (fun a ↦ (b a).b) s) (h₁ : BoundedTable (fun a ↦ (b a).e) t)
    (hc : ClearsBase P A B) {w : ι → ℕ} (hw : ∀ a, (b a).w = w)
    (hm : ∀ j, FixedMark A (m j)) (hc' : CommonMarks (fun a ↦ (b a).b) m)
    (he : ∀ i l, Determined (fun j ↦ m j i) ((P i).sections (w l)) ((b i).b l))
    (hd : ∀ i j, Nonempty (S i ≃ₐ[A] S j) → i = j) : Finite I := by
  let U := table (fun a ↦ (b a).b) s ∪ table (fun a ↦ (b a).e) t ∪
    markTable (fun a ↦ (b a).b) m
  let R := Algebra.adjoin k U
  have hu : U.Finite := ((finite_table _ hfs h₀).union
    (finite_table _ hft h₁)).union (Set.finite_range _)
  have : FiniteType k R := FiniteType.adjoin_of_finite hu
  have : IsNoetherianRing R := FiniteType.isNoetherianRing k R
  have hr (i : I) : RigidPoint (point R i) :=
    rigid_family (b := b) hs ht h₀ h₁ rfl hc hw hm hc' i (he i)
  have : Finite {f : R →ₐ[k] k | RigidPoint f} := (finite_rigidPoint k R).to_subtype
  let f (i : I) : {f : R →ₐ[k] k | RigidPoint f} := ⟨point R i, hr i⟩
  apply Finite.of_injective f
  intro i j h
  apply hd i j
  exact equiv_of_same_table (b := fun a ↦ (b a).b) hs
    (fun _ hx ↦ Algebra.subset_adjoin (show _ ∈ U from .inl (.inl hx)))
    (congrArg Subtype.val h)

end Algebra.CurveCovers
