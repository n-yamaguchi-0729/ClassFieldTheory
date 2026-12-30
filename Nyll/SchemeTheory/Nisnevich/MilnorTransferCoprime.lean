/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-!
# Splitting small-degree polynomials over a prime-to-p extension

Adjoining one root at a time leaves the degree of each step strictly
smaller than the given prime. No separability is needed.
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.RingMilnor.BassTate

open Polynomial IntermediateField Module

variable {F : Type u} [Field F] {p : ℕ} (hp : p.Prime)

include hp

theorem exists_root_coprime (f : F[X]) (hf : 0 < f.natDegree) (hd : f.natDegree < p) :
    ∃ (H : Type u) (_ : Field H) (_ : Algebra F H) (_ : FiniteDimensional F H),
      p.Coprime (finrank F H) ∧ ∃ a : H, (f.map (algebraMap F H)).IsRoot a := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_aeval_eq_zero (AlgebraicClosure F) f
    (degree_ne_of_natDegree_ne hf.ne')
  have hi := Algebra.IsIntegral.isIntegral (R := F) a
  let := adjoin.finiteDimensional hi
  refine ⟨F⟮a⟯, inferInstance, inferInstance, inferInstance, ?_, AdjoinSimple.gen F a, ?_⟩
  · apply Nat.coprime_of_lt_prime finrank_pos.ne' _ hp
    rw [adjoin.finrank hi]
    exact lt_of_le_of_lt (natDegree_le_of_dvd (minpoly.dvd F a ha)
      (ne_zero_of_natDegree_gt hf)) hd
  · rw [IsRoot.def, eval_map_algebraMap]
    apply (F⟮a⟯).val.injective
    change (F⟮a⟯).val _ = (F⟮a⟯).val 0
    rw [map_zero, ← aeval_algHom_apply (F⟮a⟯).val]
    exact ha

theorem exists_split_coprime (f : F[X]) (hd : f.natDegree < p) :
    ∃ (H : Type u) (_ : Field H) (_ : Algebra F H) (_ : FiniteDimensional F H),
      p.Coprime (finrank F H) ∧ (f.map (algebraMap F H)).Splits := by
  induction hn : f.natDegree generalizing F with
  | zero =>
    refine ⟨F, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
    · rw [finrank_self]
      exact Nat.coprime_one_right _
    · apply Splits.of_natDegree_le_one
      rw [natDegree_map, hn]
      exact Nat.zero_le _
  | succ n ih =>
    have hn' : 0 < f.natDegree := hn.symm ▸ Nat.succ_pos _
    obtain ⟨G, _, _, _, hg, a, ha⟩ := exists_root_coprime hp f hn' hd
    let g := f.map (algebraMap F G) /ₘ (X - C a)
    have hl : g.natDegree = n := by
      unfold g
      rw [natDegree_divByMonic _ (monic_X_sub_C _), natDegree_map,
        natDegree_X_sub_C, hn, Nat.succ_sub_one]
    obtain ⟨H, _, _, _, hh, hs⟩ := ih g (by omega) hl
    let := ((algebraMap G H).comp (algebraMap F G)).toAlgebra
    let : IsScalarTower F G H := IsScalarTower.of_algebraMap_eq' rfl
    let := FiniteDimensional.trans F G H
    refine ⟨H, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
    · rw [← finrank_mul_finrank F G H, Nat.coprime_mul_iff_right]
      exact ⟨hg, hh⟩
    · have he : (X - C a) * g = f.map (algebraMap F G) := mul_divByMonic_eq_iff_isRoot.mpr ha
      rw [IsScalarTower.algebraMap_eq F G H, ← Polynomial.map_map, ← he, Polynomial.map_mul]
      exact ((Splits.X_sub_C a).map _).mul hs

theorem exists_split_family_coprime {n : ℕ} (f : Fin n → F[X])
    (hd : ∀ i, (f i).natDegree < p) :
    ∃ (H : Type u) (_ : Field H) (_ : Algebra F H) (_ : FiniteDimensional F H),
      p.Coprime (finrank F H) ∧ ∀ i, ((f i).map (algebraMap F H)).Splits := by
  induction n generalizing F with
  | zero =>
    refine ⟨F, inferInstance, inferInstance, inferInstance, ?_, fun i => Fin.elim0 i⟩
    rw [finrank_self]
    exact Nat.coprime_one_right _
  | succ n ih =>
    obtain ⟨G, _, _, _, hg, hs⟩ := exists_split_coprime hp (f 0) (hd 0)
    let g (i : Fin n) := (f i.succ).map (algebraMap F G)
    have hl (i : Fin n) : (g i).natDegree < p := by
      unfold g
      rw [natDegree_map]
      exact hd _
    obtain ⟨H, _, _, _, hh, ht⟩ := ih g hl
    let := ((algebraMap G H).comp (algebraMap F G)).toAlgebra
    let : IsScalarTower F G H := IsScalarTower.of_algebraMap_eq' rfl
    let := FiniteDimensional.trans F G H
    refine ⟨H, inferInstance, inferInstance, inferInstance, ?_, ?_⟩
    · rw [← finrank_mul_finrank F G H, Nat.coprime_mul_iff_right]
      exact ⟨hg, hh⟩
    · intro i
      rw [IsScalarTower.algebraMap_eq F G H, ← Polynomial.map_map]
      cases i using Fin.cases with
      | zero => exact hs.map _
      | succ i => exact ht i

end AlgebraicGeometry.RingMilnor.BassTate
