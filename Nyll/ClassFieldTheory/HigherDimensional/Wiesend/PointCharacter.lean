/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.ResidueAlgebraicClosureDegree
public import Nyll.GaloisCohomology.Topology.FrobeniusPowers
public import Mathlib.GroupTheory.OrderOfElement

/-! # Discrete characters of finite fields with a prescribed value -/

public section

open LocalClassFieldTheory ClassFormation GaloisCohomology

namespace HigherDimensionalClassFieldTheory.Wiesend

variable (E : Type*) [Field E] [Finite E] {T : Type*} [AddCommGroup T]
    [TopologicalSpace T] [DiscreteTopology T]

/-- A torsion element specifies a unique continuous homomorphism on the
absolute Galois group of a finite field, with that value on Frobenius. -/
theorem existsUnique_pointCharacter (t : T) (ht : IsOfFinAddOrder t) :
    ∃! ψ : Gal(SeparableClosure E/E) →ₜ* Multiplicative T,
      let := Fintype.ofFinite E
      ψ (FiniteField.frobeniusAlgEquivOfAlgebraic E (SeparableClosure E)) =
        Multiplicative.ofAdd t := by
  let := Fintype.ofFinite E
  obtain ⟨n, hn, hnt⟩ := ht.exists_nsmul_eq_zero
  have : NeZero n := ⟨hn.ne'⟩
  let v : {g : ℤ →+ T // g n = 0} := ⟨zmultiplesHom T t, by
    change (n : ℤ) • t = 0
    rwa [natCast_zsmul]⟩
  let u := ZMod.lift n v
  let r := u.comp (zHatReduction n hn).toAddMonoidHom
  have hc : Continuous r := (continuous_of_discreteTopology (f := u)).comp
    (zHatReduction n hn).continuous_toFun
  let f : Multiplicative ZHat →ₜ* Multiplicative T := ⟨r.toMultiplicative, hc⟩
  have : PerfectField (SeparableClosure E) := Algebra.IsAlgebraic.perfectField E
  let ψ := f.comp (residueAbsoluteDegreeIn E (SeparableClosure E))
  let σ := FiniteField.frobeniusAlgEquivOfAlgebraic E (SeparableClosure E)
  have he : ψ σ = Multiplicative.ofAdd t := by
    change f (residueAbsoluteDegreeIn E _ (FiniteField.frobeniusAlgEquivOfAlgebraic E _)) = _
    rw [residueAbsoluteDegreeIn_frobenius]
    apply Multiplicative.ext
    change u (zHatReduction n hn 1) = t
    rw [show (1 : ZHat) = ((1 : ℤ) : ZHat) by simp, zHatReduction_intCast]
    change ZMod.lift n v _ = _
    rw [ZMod.lift_coe]
    exact one_zsmul t
  refine ⟨ψ, he, fun g hg ↦ ?_⟩
  have : T2Space (Multiplicative T) := (inferInstance : T2Space T)
  apply DFunLike.coe_injective
  apply (denseRange_frobenius_pow E (SeparableClosure E)).equalizer g.continuous ψ.continuous
  funext m
  change g (σ ^ m) = ψ (σ ^ m)
  rw [map_pow, map_pow, he, show g σ = _ from hg]

end HigherDimensionalClassFieldTheory.Wiesend
