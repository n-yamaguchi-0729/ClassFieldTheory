/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ArithmeticDivisorMap
public import Nyll.SchemeTheory.Nisnevich.Gluing

/-! # Gluing finitely many local congruence classes

For each nonzero local class choose a scalar representative. Around
each point discard the other places in the support of the prescribed
family and the other places where its chosen scalar is nontrivial.
On the resulting open cover the scalar divisors have matching germs. -/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry.Scheme.Nisnevich IsDedekindDomain
open HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.KatoSaito

variable (K : Type u) [Field K] [NumberField K] (I : Ideal (𝓞 K)) (hI : I ≠ ⊥)

local notation "R" => 𝓞 K
local notation "V" => HeightOneSpectrum R
local notation "ξ" v:max => PrimeSpectrum.mk (HeightOneSpectrum.asIdeal v)
  (HeightOneSpectrum.isPrime v)
local notation "X" => Spec (CommRingCat.of R)
local notation "T" => baseObject X
local notation "η" => Spec.map (CommRingCat.ofHom (algebraMap R K))
local notation "J" => specIdealSheafOrderIso R
local notation "F" => divisorSheaf η (J I)
local notation "P" => scalarDivisor η (J I) T
local notation "Dₘ" => globalDivisors η (J I)
local notation "A" v:max => Kˣ ⧸ congruenceAt K I v

attribute [local instance] Affine.dominant_spec_fraction

private theorem exists_scalar_family (d : modulusDivisors K I) :
    ∃ a : PrimeSpectrum R → Additive Kˣ,
      ∀ v : V, (QuotientGroup.mk (a (ξ v)).toMul : A v) = d.val v := by
  classical
  have h (x : PrimeSpectrum R) :
      ∃ a : Additive Kˣ, ∀ v : V, ξ v = x → (QuotientGroup.mk a.toMul : A v) = d.val v := by
    by_cases hx : ∃ v : V, ξ v = x
    · obtain ⟨v, rfl⟩ := hx
      obtain ⟨b, hb⟩ := QuotientGroup.mk_surjective (d.val v)
      refine ⟨Additive.ofMul b, fun w hw => ?_⟩
      have hw' : w = v := HeightOneSpectrum.ext (congrArg PrimeSpectrum.asIdeal hw)
      subst w
      exact hb
    · exact ⟨0, fun v hv => (hx ⟨v, hv⟩).elim⟩
  choose a ha using h
  exact ⟨a, fun v => ha _ v rfl⟩

private theorem exists_open_avoiding_other_places (S : Set V) (hS : S.Finite)
    (x : PrimeSpectrum R) :
    ∃ U : (X).Opens, x ∈ U ∧ ∀ v ∈ S, ξ v ∈ U → ξ v = x := by
  let B := {v ∈ S | ξ v ≠ x}
  have hB := hS.subset (show B ⊆ S from fun _ h => h.1)
  let Z := ⋃ v ∈ B, ({ξ v} : Set (PrimeSpectrum R))
  have hZ : IsClosed Z := hB.isClosed_biUnion fun v _ =>
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr (HeightOneSpectrum.isMaximal v)
  refine ⟨⟨Zᶜ, hZ.isOpen_compl⟩, ?_, ?_⟩
  · intro hx
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hx
    obtain ⟨h, he⟩ := Set.mem_iUnion.mp hv
    exact h.2 (Set.mem_singleton_iff.mp he).symm
  · intro v hv h
    by_contra he
    exact h (Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr ⟨⟨hv, he⟩, rfl⟩⟩)

include hI in
private theorem scalar_family_compatible (d : modulusDivisors K I)
    (a : PrimeSpectrum R → Additive Kˣ)
    (ha : ∀ v : V, (QuotientGroup.mk (a (ξ v)).toMul : A v) = d.val v)
    (x : PrimeSpectrum R) :
    ∃ U : (X).Opens, x ∈ U ∧ ∀ y ∈ U, AgreeAtPoint F y (P (a x)) (P (a y)) := by
  have hd := (mem_modulusDivisors K I d.val).mp d.property
  have hs := finite_localValue_support K I hI (P (a x))
  obtain ⟨U, hx, hU⟩ := exists_open_avoiding_other_places K _ (hd.union hs) x
  refine ⟨U, hx, ?_⟩
  intro y hy
  by_cases he : y = x
  · subst y
    exact AgreeAt.of_eq rfl
  by_cases hy0 : y.asIdeal = ⊥
  · have e : y = (⊥ : PrimeSpectrum R) := PrimeSpectrum.ext hy0
    subst y
    exact (Affine.scalar_zero_generic R K I hI _).trans
      (Affine.scalar_zero_generic R K I hI _).symm
  let v : V := ⟨y.asIdeal, y.isPrime, hy0⟩
  have hdv : d.val v = 1 := by
    by_contra h
    exact he (hU v (Or.inl h) hy)
  have hsv : localValue K I hI (P (a x)) v = 1 := by
    by_contra h
    exact he (hU v (Or.inr h) hy)
  rw [localValue_scalar] at hsv
  exact (agree_scalars_at_iff K I hI v (a x) (a y)).mpr (hsv.trans ((ha v).trans hdv).symm)

/-- Every finitely supported family of congruence classes is the
family of germs of a global Nisnevich divisor section. -/
theorem toModulusDivisors_surjective : Function.Surjective (toModulusDivisors K I hI) := by
  intro d
  obtain ⟨a, ha⟩ := exists_scalar_family K I d.toMul
  obtain ⟨D, hD, _⟩ := existsUnique_of_local_representatives («F» := F) (U := T)
    (fun x => P (a x)) (scalar_family_compatible K I hI d.toMul a ha)
  refine ⟨D, Additive.toMul.injective (Subtype.ext ?_)⟩
  funext v
  exact ((localValue_eq_mk_iff K I hI D v (a (ξ v))).mpr (hD _)).trans (ha v)

/-- Global divisor sections are exactly the local direct sum used in
the arithmetic presentation of the finite ray class group. -/
def arithmeticDivisorEquiv : Dₘ ≃+ Additive (modulusDivisors K I) :=
  AddEquiv.ofBijective (toModulusDivisors K I hI)
    ⟨toModulusDivisors_injective K I hI, toModulusDivisors_surjective K I hI⟩

end HigherDimensionalClassFieldTheory.KatoSaito
