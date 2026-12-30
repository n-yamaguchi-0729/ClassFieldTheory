/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.DegreeSpecialization
public import Nyll.SchemeTheory.Morphisms.FiniteEtaleMultisection
import Mathlib.Algebra.Field.ULift
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Comparing character values at a fixed point by twisting -/

@[expose] public section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry SemilinearDescent

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k E : Type u} [Field k] [Finite k] [Field E] [Fintype E] [Algebra k E]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p]
    [IsSeparated p] [QuasiCompact p] {T : Type v} [AddCommGroup T] [TopologicalSpace T]
    [DiscreteTopology T] (ht : IsAddTorsion T) (φ : Classes p →+ T) (hφ : Continuous φ)

omit [QuasiCompact p] [TopologicalSpace T] [DiscreteTopology T] in
/-- Frobenius values on an open, tested on geometric lifts that transform
by a specified power of an automorphism. -/
def LiftValues (U : X.Opens) (j : Y ⟶ X) (s : Y ⟶ Y) (t : T) : Prop :=
  ∀ {F : Type u} [Field F] [Fintype F] (v : Spec (.of F) ⟶ X), Set.range v ⊆ U →
    ∀ (n : ℕ) (a : Spec (.of (AlgebraicClosure F)) ⟶ Y),
      a ≫ j = Spec.algebraMap F (AlgebraicClosure F) ≫ v →
      Spec.map (CommRingCat.ofHom (FiniteField.frobeniusAlgEquivOfAlgebraic F
        (AlgebraicClosure F)).toRingHom) ≫ a = a ≫ (End.of s ^ n).asHom →
      φ (fieldClass p v) = n • t

variable (q : Y ⟶ Spec (.of E)) [Smooth q] (j : Y ⟶ X)
    (hj : j ≫ p = q ≫ Spec.algebraMap k E) {s : Y ⟶ Y} (U : X.Opens)
    (hu : Dense (j ⁻¹' (U : Set X))) (t : T) (he : LiftValues p φ U j s t)
    {x : Spec (.of E) ⟶ Y}

include ht hφ hj hu he in
/-- The value at the fixed point is determined by values on the dense
open of the twist, even when the point itself lies on the boundary. -/
theorem value_of_twist {L : Type u} [Field L] [Finite L] [Algebra E L]
    (D : Twist L q j s x) : φ (fieldClass p (x ≫ j)) = t := by
  have := D.etale_b
  have := D.surjective_b
  have := Flat.epi_of_flat_of_surjective D.b
  have hD : D.i ≫ p = D.q ≫ Spec.algebraMap k E := by
    apply (cancel_epi D.b).mp
    rw [← Category.assoc, ← D.over, Category.assoc, hj, ← Category.assoc D.a,
      ← D.src.w, D.tgt.w, Category.assoc]
  have := D.smooth
  obtain ⟨V, hv, ha, _⟩ := Smooth.exists_isAffineOpen_isIntegral_nhd D.q (D.y default)
  have : IsAffine V.toScheme := ha
  have h : Set.range D.y ⊆ Set.range V.ι := by
    rintro _ ⟨a, rfl⟩
    rw [Subsingleton.elim a default]
    exact ⟨⟨_, hv⟩, rfl⟩
  let v := IsOpenImmersion.lift V.ι D.y h
  have hv' : v ≫ V.ι = D.y := IsOpenImmersion.lift_fac V.ι D.y h
  have hU : (((V.ι ≫ D.i) ⁻¹ᵁ U : V.toScheme.Opens) : Set V.toScheme).Nonempty :=
    ((D.dense_preimage U hu).preimage V.ι.isOpenMap).nonempty
  rw [← D.image, ← hv', Category.assoc]
  apply value_of_open_degree p ht φ hφ (V.ι ≫ D.q) (V.ι ≫ D.i)
    (by rw [Category.assoc, hD, Category.assoc]) _ hU t _ v
    (by rw [← Category.assoc, hv', D.rational])
  intro F _ _ _ a hq ha
  let := Fintype.ofFinite F
  obtain ⟨b, hb, hσ⟩ := D.exists_lift (AlgebraicClosure F) (a ≫ V.ι)
    (by rw [Category.assoc]; exact hq)
  rw [← Category.assoc]
  exact he _ (by rintro _ ⟨u, rfl⟩; exact ha (Set.mem_range_self u))
    (Module.finrank E F) b hb hσ

include ht hφ hj hu he in
omit [Fintype E] in
theorem value_of_periodic [Finite E] [IsAffine X] [IsAffine Y] [IsIso s] (n : ℕ) (hn : 0 < n)
    (hs : End.of s ^ n = 1) (hsq : s ≫ q = q) (hsj : s ≫ j = j)
    (hx : x ≫ q = 𝟙 _) (hsx : x ≫ s = x) : φ (fieldClass p (x ≫ j)) = t := by
  let := Fintype.ofFinite E
  have : NeZero n := ⟨hn.ne'⟩
  have : Fact (ringChar E).Prime := ⟨CharP.char_is_prime E _⟩
  let L := ULift.{u} (FiniteField.Extension E (ringChar E) n)
  have hL : Module.finrank E L = n := by
    unfold L
    rw [finrank_ulift, FiniteField.finrank_extension]
  obtain ⟨D⟩ := nonempty_twist L q j s x hsq hsj hx hsx (hL.symm ▸ hs)
  exact value_of_twist p ht φ hφ q j hj U hu t he D

end HigherDimensionalClassFieldTheory.Wiesend
