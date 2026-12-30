/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Degree
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.KernelLifting
public import Nyll.ProCGroups.Abelian.DegreeCharacters
public import Nyll.SchemeTheory.Cycles.Zero.PrimeDescent

/-! # A primary character detecting the kernel after extensions of constants -/

public section

universe u

open CategoryTheory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

/-- If reciprocity kills a nonzero class on a variety with a cycle of degree one,
one primary character detects the kernel over every extension of degree prime to
its prime. Its value on a suitable lifted class has order exactly that prime.
The character vanishes at a closed point of degree prime to the same prime. -/
theorem exists_primary_character_obstruction
    {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (z : Spec (.of Ω) ⟶ X) (hdeg : Function.Surjective (ChowZero.degree p))
    (a : ChowZero p) (ha : reciprocity p z a = 0) (hne : a ≠ 0) :
    ∃ (ℓ : ℕ) (_ : ℓ.Prime) (x : closedPoints X) (_ : Nat.Coprime (p.residueDegree x.val) ℓ)
      (χ : ChowZero p →+ AddCircle (1 : ℚ)), IsPrimaryCharacter ℓ χ ∧
      χ (ChowZero.classOf p (ZeroCycle.point x)) = 0 ∧
      ∀ {L : Type u} [Field L] [Finite L] [Algebra k L], Nat.Coprime (Module.finrank k L) ℓ →
        ∀ {Y : Scheme.{u}} [IsIntegral Y] (q : Y ⟶ Spec (.of L)) [IsProper q]
          (f : Y ⟶ X) [IsFinite f], IsPullback f q p (ξ k L) →
          ∀ {A : Type u} [Field A] [IsSepClosed A] (w : Spec (.of A) ⟶ Y),
            ∃ b : ChowZero q, reciprocity q w b = 0 ∧
              addOrderOf (χ (ChowZero.intrinsicPush q p f b)) = ℓ := by
  have h0 : ChowZero.degree p a = 0 :=
    reciprocity_ker_le_degree_ker p z (show a ∈ (reciprocity p z).ker from ha)
  obtain ⟨ℓ, hℓ, hl⟩ := Nat.exists_prime_and_dvd (mt AddMonoid.addOrderOf_eq_one_iff.mp hne)
  obtain ⟨d, hd⟩ := hdeg 1
  obtain ⟨c, rfl⟩ := ChowZero.classOf_surjective p d
  rw [ChowZero.degree_classOf] at hd
  obtain ⟨x, _, hx⟩ := ZeroCycle.exists_coprime_residueDegree_of_degree_one p c hd hℓ
  have ht : ChowZero.degree p (ChowZero.classOf p (ZeroCycle.point x)) ≠ 0 := by
    rw [ChowZero.degree_classOf, ZeroCycle.degree_point]
    exact (Int.natCast_pos.mpr (p.residueDegree_pos_of_closed x)).ne'
  obtain ⟨χ, hχ, hχx, hχa⟩ :=
    exists_primary_character_of_degree_eq_zero_of_dvd (ChowZero.degree p) ht h0 hℓ hl
  refine ⟨ℓ, hℓ, x, hx, χ, hχ, hχx, ?_⟩
  intro L _ _ _ hc Y _ q _ f _ hf A _ _ w
  obtain ⟨a, rfl⟩ := ChowZero.classOf_surjective p a
  rw [reciprocity_classOf] at ha
  obtain ⟨b, hb, he⟩ := exists_kernel_push_of_isPullback p z q w f hf a ha
  have hc' : Nat.Coprime (addOrderOf (χ (ChowZero.classOf p a))) ((Module.finrank k L) ^ 2) :=
    hχa.symm ▸ (hc.pow_left 2).symm
  refine ⟨ChowZero.classOf q b, (reciprocity_classOf q w b).trans hb, ?_⟩
  rw [he, map_nsmul, hc'.addOrderOf_nsmul, hχa]

end HigherDimensionalClassFieldTheory
