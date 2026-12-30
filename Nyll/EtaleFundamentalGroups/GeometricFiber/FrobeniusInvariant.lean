/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.Abelian.ProcyclicBounds
public import Nyll.ProCGroups.Abelian.DenseAction
public import Nyll.GaloisCohomology.Topology.FrobeniusGenerator
public import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticClosureKernel
public import Nyll.EtaleFundamentalGroups.GeometricFiber.GeometricAbelianGaloisAction

/-! # The exponent of Frobenius-invariant geometric characters -/

public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable (k L : Type u) [Field k] [Finite k] [Field L] [Algebra k L] [IsSepClosure k L]
    {X : Scheme.{u}} [CompactSpace X] [QuasiSeparatedSpace X]
    (p : X ⟶ Spec (.of k)) [ConnectedSpace ↥(Limits.pullback (ξ k L) p)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (y : Spec (.of Ω) ⟶ Limits.pullback (ξ k L) p)

local notation "C" => TopologicalAbelianization π₁ᵉᵗ(y)
local notation "z" => y ≫ Limits.pullback.snd (ξ k L) p

/-- Every Frobenius-invariant character of the geometric abelianization
is killed by the size of the geometric part of the arithmetic abelianization.
The bound is effective when this kernel is finite. -/
theorem pow_card_ker_of_frobenius_invariant {A : Type v} [CommGroup A]
    [TopologicalSpace A] [T2Space A] (χ : C →ₜ* A)
    (hχ : let := Fintype.ofFinite k
      ∀ a, χ (geometricAbelianGaloisAction k L X p y
        (FiniteField.frobeniusAlgEquivOfAlgebraic k L) a) = χ a) (a : C) :
    χ a ^ Nat.card (abelianArithmetic k (AlgebraicClosure k) p z).toMonoidHom.ker = 1 := by
  let := Fintype.ofFinite k
  have : IsSepClosed L := IsSepClosure.sep_closed k
  let ρ := geometricAbelianGaloisAction k L X p y
  let π := arithmeticFundamentalGroupHom k L p z
  let e := geometricFundamentalGroupKernelEquiv k L X p y
  let f := abelianArithmetic k L p z
  let u := TopologicalAbelianization.mkₜ π₁ᵉᵗ(y)
  let ψ := χ.comp (u.comp (ContinuousMonoidHom.ofClass e.symm))
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic k L
  have hd := GaloisCohomology.dense_frobenius_zpowers k L
  have hg (g : π₁ᵉᵗ(z)) (v : π.toMonoidHom.ker) :
      ψ (MulAut.conjNormal g v) = ψ v := by
    have hd' : ρ (π g) (u (e.symm v)) = u (e.symm (MulAut.conjNormal g v)) := by
      apply geometricAbelianGaloisAction_mk_of_conjugate
      change (e (e.symm _)).val = g * (e (e.symm v)).val * g⁻¹
      rw [e.apply_symm_apply, e.apply_symm_apply]
      rfl
    change χ (u (e.symm _)) = χ (u (e.symm v))
    rw [← hd']
    exact invariant_of_dense_zpowers ρ
      (continuous_geometricAbelianGaloisAction_joint k L X p y) σ hd χ hχ _ _
  have hs : Function.Surjective π := (arithmetic_exactSequence_of_isSepClosure k L X p y).2.1
  obtain ⟨b, rfl⟩ := TopologicalAbelianization.surjective_mk _ a
  have he := pow_card_eq_one_of_procyclic_invariant π hs σ hd f
    (abelianArithmetic_mk k L p z) ψ hg (e b)
  change χ (u (e.symm (e b))) ^ Nat.card (abelianArithmetic k L p z).toMonoidHom.ker = 1 at he
  rw [e.symm_apply_apply, abelianArithmetic_ker_eq p z (AlgebraicClosure k)] at he
  exact he

end AlgebraicGeometry.FiniteEtale
