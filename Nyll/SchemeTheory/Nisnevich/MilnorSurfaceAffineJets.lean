/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-! # Simultaneous rational jets at finitely many closed points

The Chinese remainder theorem on a common affine neighbourhood lets us
prescribe finite jets at the selected points. No smoothness or separation
assumption is used. -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

variable {ι : Type v} [Finite ι]

private theorem exists_localized_jets {R : Type u} [CommRing R] (p : ι → Ideal R)
    [∀ i, (p i).IsMaximal] (hp : Function.Injective p)
    (S : ι → Type u) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    [∀ i, IsLocalization.AtPrime (S i) (p i)] [∀ i, IsLocalRing (S i)]
    (n : ι → ℕ) (b : ∀ i, S i) :
    ∃ a : R, ∀ i, algebraMap R (S i) a - b i ∈ maximalIdeal (S i) ^ n i := by
  let e (i : ι) := IsLocalization.AtPrime.equivQuotMaximalIdealPow (p i) (S i) (n i)
  have hc : Pairwise (fun i j => IsCoprime (p i ^ n i) (p j ^ n j)) :=
    fun _ _ h => (Ideal.isCoprime_of_isMaximal (hp.ne h)).pow
  obtain ⟨a, ha⟩ := Ideal.pi_quotient_surjective (I := fun i => p i ^ n i) hc
    (fun i => (e i).symm (Ideal.Quotient.mk _ (b i)))
  refine ⟨a, fun i => Ideal.Quotient.eq.mp ?_⟩
  rw [← IsLocalization.AtPrime.equivQuotMaximalIdealPow_apply_mk (p i)]
  exact (congrArg (e i) (ha i)).trans (AlgEquiv.apply_symm_apply _ _)

variable {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U)

theorem maximal_primeIdealOf (x : X) (h : x ∈ U) (hc : IsClosed ({x} : Set X)) :
    (hU.primeIdealOf ⟨x, h⟩).asIdeal.IsMaximal := by
  apply (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp
  have he : hU.fromSpec ⁻¹' {x} = {hU.primeIdealOf ⟨x, h⟩} := by
    ext p
    change hU.fromSpec p = x ↔ p = _
    exact ⟨fun hp => hU.fromSpec.isOpenEmbedding.injective
      (hp.trans (hU.fromSpec_primeIdealOf ⟨x, h⟩).symm),
      fun hp => hp.symm ▸ hU.fromSpec_primeIdealOf ⟨x, h⟩⟩
  have hpre := hc.preimage hU.fromSpec.continuous
  rw [he] at hpre
  exact hpre

variable (x : ι → X) (hx : Function.Injective x) (hc : ∀ i, IsClosed ({x i} : Set X))

include hx hc hU in
theorem exists_section_jets (hi : ∀ i, x i ∈ U) (n : ι → ℕ)
    (b : ∀ i, X.presheaf.stalk (x i)) :
    ∃ a : Γ(X, U), ∀ i, X.presheaf.germ U (x i) (hi i) a - b i ∈
      maximalIdeal (X.presheaf.stalk (x i)) ^ n i := by
  let y (i : ι) : U := ⟨x i, hi i⟩
  let p (i : ι) := (hU.primeIdealOf (y i)).asIdeal
  have hp : Function.Injective p := by
    intro i j e
    have h := congrArg hU.fromSpec (PrimeSpectrum.ext e)
    exact hx ((hU.fromSpec_primeIdealOf (y i)).symm.trans
      (h.trans (hU.fromSpec_primeIdealOf (y j))))
  let : ∀ i, (p i).IsMaximal := fun i => maximal_primeIdealOf hU _ (hi i) (hc i)
  let S (i : ι) := X.presheaf.stalk (x i)
  let : ∀ i, Algebra Γ(X, U) (S i) :=
    fun i => TopCat.Presheaf.algebra_section_stalk X.presheaf (y i)
  let : ∀ i, IsLocalization.AtPrime (S i) (p i) := fun i => hU.isLocalization_stalk (y i)
  exact exists_localized_jets p hp (fun i => S i) n b

/-- Every finite subset lies in a common affine open. -/
def HasCommonAffine (X : Scheme.{u}) : Prop :=
  ∀ s : Set X, s.Finite → ∃ U : X.Opens, IsAffineOpen U ∧ s ⊆ U

include hx hc in
theorem exists_rational_jets [IsIntegral X] (hX : HasCommonAffine X)
    (n : ι → ℕ) (b : ∀ i, X.presheaf.stalk (x i)) :
    ∃ a : X.functionField, ∀ i, ∃ t : X.presheaf.stalk (x i),
      algebraMap (X.presheaf.stalk (x i)) X.functionField t = a ∧
        t - b i ∈ maximalIdeal (X.presheaf.stalk (x i)) ^ n i := by
  cases isEmpty_or_nonempty ι with
  | inl h => exact ⟨0, isEmptyElim⟩
  | inr h =>
    obtain ⟨U, hU, hmem⟩ := hX (Set.range x) (Set.finite_range x)
    have hi (i : ι) : x i ∈ U := hmem ⟨i, rfl⟩
    obtain ⟨a, ha⟩ := exists_section_jets hU x hx hc hi n b
    let : Nonempty U := ⟨⟨_, hi h.some⟩⟩
    exact ⟨X.germToFunctionField U a, fun i =>
      ⟨_, X.algebraMap_germ_eq_germToFunctionField (hi i) a, ha i⟩⟩

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
