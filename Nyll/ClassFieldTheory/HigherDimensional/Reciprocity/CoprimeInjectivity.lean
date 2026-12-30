/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.GaloisKernel
public import Nyll.SchemeTheory.Cycles.Zero.FiniteFieldExtension
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FieldCoverQuotient
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Data.Finsupp.SMulWithZero

/-! # Injectivity of reciprocity by descent through extensions of constants -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (x : Spec (.of Ω) ⟶ X)

/-- After a constant field extension, a cycle in the kernel lifts with a
factor equal to the square of the degree of the extension. The lift is
supported above the original cycle. -/
theorem exists_artin_zero_push_eq_sq_finrank_smul
    (K : Type u) [Field K] [Finite K] [Algebra k K] [IsIntegral (Limits.pullback p (ξ k K))]
    {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (y : Spec (.of Ω') ⟶ Limits.pullback p (ξ k K))
    (a : ZeroCycle X) (ha : artin p x a = 0) :
    let := ZeroCycle.finite_specMap (k := k) K
    let := LocallyOfFiniteType.jacobsonSpace p
    ∃ c : ZeroCycle (Limits.pullback p (ξ k K)),
      artin (Limits.pullback.snd p (ξ k K)) y c = 0 ∧
      ZeroCycle.push (Limits.pullback.fst p (ξ k K)) c = (Module.finrank k K) ^ 2 • a ∧
      ∀ v ∈ c.support, ∃ u ∈ a.support, Limits.pullback.fst p (ξ k K) v.val = u.val := by
  have : Module.Finite k K := .of_finite
  intro fin jac
  let f := Limits.pullback.fst p (ξ k K)
  let q := Limits.pullback.snd p (ξ k K)
  have hf : IsGalois (mk f) := isGalois_mk_pullback_fst p (ξ k K)
    (EtaleFundamentalGroups.fieldFiniteEtaleCover_isGalois k K) y
  obtain ⟨b, hb⟩ := ZeroCycle.exists_push_eq_finrank_smul K p a
  obtain ⟨c, hc, hpush, hs⟩ :=
    exists_artin_zero_push_eq_finrank_smul_of_isGalois p x q y f hf b (by
      rw [hb, map_nsmul, ha, smul_zero])
  have hs' : ∀ v ∈ c.support, ∃ u ∈ a.support, f v.val = u.val := by
    intro v hv
    have hv' := hs v hv
    rw [hb] at hv'
    exact ⟨f.onClosedPoints v, Finsupp.support_smul hv', rfl⟩
  have he (z : X) : f.finrank z = Module.finrank k K := by
    rw [Scheme.Hom.finrank_pullback_fst]
    exact (Scheme.Hom.finrank_SpecMap_algebraMap k K _).trans
      (by rw [Module.rankAtStalk_eq_finrank_of_free]; rfl)
  refine ⟨c, hc, ?_, hs'⟩
  rw [hpush, he, hb, ← mul_smul, ← sq]

/-- A single kernel class can be tested over a finite extension by using
only cycles above the support of its given representative. -/
theorem sq_finrank_smul_classOf_eq_zero_of_support
    (K : Type u) [Field K] [Finite K] [Algebra k K] [IsIntegral (Limits.pullback p (ξ k K))]
    {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (y : Spec (.of Ω') ⟶ Limits.pullback p (ξ k K))
    (a : ZeroCycle X) (ha : reciprocity p x (ChowZero.classOf p a) = 0)
    (h : ∀ c : ZeroCycle (Limits.pullback p (ξ k K)),
      (∀ v ∈ c.support, ∃ u ∈ a.support, Limits.pullback.fst p (ξ k K) v.val = u.val) →
      artin (Limits.pullback.snd p (ξ k K)) y c = 0 →
      ChowZero.classOf (Limits.pullback.snd p (ξ k K)) c = 0) :
    (Module.finrank k K) ^ 2 • ChowZero.classOf p a = 0 := by
  have := ZeroCycle.finite_specMap (k := k) K
  have := LocallyOfFiniteType.jacobsonSpace p
  rw [reciprocity_classOf] at ha
  obtain ⟨c, hc, he, hs⟩ := exists_artin_zero_push_eq_sq_finrank_smul p x K y a ha
  have hz := ChowZero.classOf_push_eq_zero (Limits.pullback.snd p (ξ k K)) p
    (Limits.pullback.fst p (ξ k K)) c (h c hs hc)
  exact ((congrArg (ChowZero.classOf p) he).trans (map_nsmul _ _ _)).symm.trans hz

/-- Over an extension of degree `n`, lifting a cycle costs one factor of
`n`, while the transfer identity costs another. Thus injectivity over the
extension annihilates the kernel over the base by `n²`. -/
theorem sq_finrank_smul_eq_zero_of_injective_reciprocity
    (K : Type u) [Field K] [Finite K] [Algebra k K] [IsIntegral (Limits.pullback p (ξ k K))]
    {Ω' : Type u} [Field Ω'] [IsSepClosed Ω']
    (y : Spec (.of Ω') ⟶ Limits.pullback p (ξ k K))
    (hi : Function.Injective (reciprocity (Limits.pullback.snd p (ξ k K)) y))
    (a : ChowZero p) (ha : reciprocity p x a = 0) : (Module.finrank k K) ^ 2 • a = 0 := by
  obtain ⟨a, rfl⟩ := ChowZero.classOf_surjective p a
  apply sq_finrank_smul_classOf_eq_zero_of_support p x K y a ha
  intro c _ hc
  exact hi (by rw [map_zero, reciprocity_classOf, hc])

private theorem eq_zero_of_coprime_sq_nsmul {A : Type*} [AddCommGroup A]
    {a : A} {n m : ℕ} (hc : Nat.Coprime n m) (hn : n ^ 2 • a = 0) (hm : m ^ 2 • a = 0) :
    a = 0 :=
  AddMonoid.addOrderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_coprimes (hc.pow 2 2)
    (addOrderOf_dvd_of_nsmul_eq_zero hn) (addOrderOf_dvd_of_nsmul_eq_zero hm))

/-- An extension used to test injectivity may depend on the representative
of the kernel class. It is enough to be able to avoid any prescribed finite
set of primes in its degree. -/
theorem injective_reciprocity_of_coprime_annihilators
    (h : ∀ a : ZeroCycle X, reciprocity p x (ChowZero.classOf p a) = 0 →
      ∀ m : ℕ, 0 < m → ∃ n : ℕ, 0 < n ∧ Nat.Coprime n m ∧
        n ^ 2 • ChowZero.classOf p a = 0) : Function.Injective (reciprocity p x) := by
  apply (injective_iff_map_eq_zero (reciprocity p x)).mpr
  intro a ha
  obtain ⟨a, rfl⟩ := ChowZero.classOf_surjective p a
  obtain ⟨m, hm, _, he⟩ := h a ha 1 Nat.one_pos
  obtain ⟨n, _, hc, he'⟩ := h a ha m hm
  exact eq_zero_of_coprime_sq_nsmul hc he' he

/-- Injectivity of unramified reciprocity descends from two extensions of
constants of coprime degrees. -/
theorem injective_reciprocity_of_coprime_extensions
    (K L : Type u) [Field K] [Field L] [Finite K] [Finite L] [Algebra k K] [Algebra k L]
    [IsIntegral (Limits.pullback p (ξ k K))] [IsIntegral (Limits.pullback p (ξ k L))]
    {A B : Type u} [Field A] [Field B] [IsSepClosed A] [IsSepClosed B]
    (y : Spec (.of A) ⟶ Limits.pullback p (ξ k K))
    (z : Spec (.of B) ⟶ Limits.pullback p (ξ k L))
    (hc : Nat.Coprime (Module.finrank k K) (Module.finrank k L))
    (hK : Function.Injective (reciprocity (Limits.pullback.snd p (ξ k K)) y))
    (hL : Function.Injective (reciprocity (Limits.pullback.snd p (ξ k L)) z)) :
    Function.Injective (reciprocity p x) := by
  apply (injective_iff_map_eq_zero (reciprocity p x)).mpr
  intro a ha
  have hn := sq_finrank_smul_eq_zero_of_injective_reciprocity p x K y hK a ha
  have hm := sq_finrank_smul_eq_zero_of_injective_reciprocity p x L z hL a ha
  exact eq_zero_of_coprime_sq_nsmul hc hn hm

end HigherDimensionalClassFieldTheory
