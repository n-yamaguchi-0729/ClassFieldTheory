/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.FiniteFrames
public import Nyll.SchemeTheory.RingTheory.CurveCovers.OppositeDegrees

/-! # Uniform polynomial tables on opposite charts -/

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
variable {A : Type*} [CommRing A] [Algebra k A]
  [∀ i, Algebra A (S i)] [∀ i, IsScalarTower k A (S i)]
variable {B : Type*} [CommRing B] [Algebra k B]
  [∀ i, Algebra B (T i)] [∀ i, IsScalarTower k B (T i)]

/-- The transition between the fixed base charts holds throughout the family. -/
structure CompatibleBase (P : ∀ i, AffinePair k (S i) (T i) (F i)) (A B : Type*)
    [CommRing A] [CommRing B] [∀ i, Algebra A (S i)] [∀ i, Algebra B (T i)] : Prop where
  /-- Clear the poles of a section of the first chart. -/
  left (a : A) : ∃ (n : ℕ) (z : B), ∀ i, (P i).l (algebraMap A (S i) a) =
    (P i).t ^ n * (P i).r (algebraMap B (T i) z)
  /-- Clear the poles of a section of the second chart. -/
  right (z : B) : ∃ (n : ℕ) (a : A), ∀ i, (P i).l (algebraMap A (S i) a) =
    (P i).t ^ n * (P i).r (algebraMap B (T i) z)

omit [Algebra k A] [Algebra k B] [∀ i, IsScalarTower k A (S i)]
  [∀ i, IsScalarTower k B (T i)] [∀ i, IsScalarTower k k[X] (S i)]
  [∀ i, IsScalarTower k k[X] (T i)] in
/-- The base section can be compared using the reciprocal coordinate. -/
lemma CompatibleBase.clears (hc : CompatibleBase P A B) : ClearsBase P A B := by
  intro a
  obtain ⟨n, z, hz⟩ := hc.left a
  refine ⟨n, z, fun i ↦ ?_⟩
  rw [hz, ← mul_assoc, mul_comm ((P i).u ^ _), AffinePair.cancel, one_mul]

omit [Algebra k B] [∀ i, IsScalarTower k B (T i)] in
/-- The first table has finite support if the splitting weights are bounded. -/
lemma CompatibleBase.left_table [Finite ι] (hc : CompatibleBase P A B)
    {W : ℕ} (hw : ∀ i j, (b i).w j ≤ W) (s : Set A) :
    BoundedTable (fun a ↦ (b a).b) s := by
  rintro _ (⟨⟨j, l⟩, rfl⟩ | ⟨a, _, rfl⟩)
  · refine finite_slots_of_degree _ _ (W + W) fun i q ↦ ?_
    apply (b i).degree_left
    exact (P i).sections_mono (Nat.add_le_add (hw i j) (hw i l))
      (AffinePair.sections_mul ((b i).bound j) ((b i).bound l))
  · obtain ⟨n, z, hz⟩ := hc.left a
    exact finite_slots_of_degree _ _ n fun i q ↦ (b i).degree_left
      (x := algebraMap A (S i) a) (n := n) ⟨_, hz i⟩ q

omit [Algebra k A] [∀ i, IsScalarTower k A (S i)] in
/-- The reciprocal table has finite support with the same weights. -/
lemma CompatibleBase.right_table [Finite ι] (hc : CompatibleBase P A B)
    {W : ℕ} (hw : ∀ i j, (b i).w j ≤ W) (t : Set B) :
    BoundedTable (fun a ↦ (b a).e) t := by
  rintro _ (⟨⟨j, l⟩, rfl⟩ | ⟨a, _, rfl⟩)
  · refine finite_slots_of_degree _ _ (W + W) fun i q ↦ ?_
    have he : (P i).l ((b i).b j * (b i).b l) =
        (P i).t ^ ((b i).w j + (b i).w l) * (P i).r ((b i).e j * (b i).e l) := by
      rw [map_mul, (b i).rel, (b i).rel, map_mul, pow_add, mul_mul_mul_comm]
    exact ((b i).degree_right he q).trans (Nat.add_le_add (hw i j) (hw i l))
  · obtain ⟨n, z, hz⟩ := hc.right a
    exact finite_slots_of_degree _ _ n fun i q ↦ (b i).degree_right (hz i) q

end Algebra.CurveCovers
