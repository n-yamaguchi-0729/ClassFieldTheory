/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.BranchNormLocal
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePointed
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # Separating one unramified factor of a finite semilocal algebra

Chinese remainders isolate any factor to the required accuracy.
If it is unramified with trivial residue extension, it also has
the same quotients as the base by powers of the maximal ideal. -/

@[expose] public section

noncomputable section

universe u

open scoped nonZeroDivisors
open IsLocalRing

namespace AlgebraicGeometry.RingMilnor.BranchNorm

open Module Algebra

variable {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (T : MaximalSpectrum S → Type u) [∀ p, CommRing (T p)] [∀ p, Algebra S (T p)]
    [∀ p, IsLocalization.AtPrime (T p) p.asIdeal]
    [∀ p, Algebra R (T p)] [∀ p, IsScalarTower R S (T p)]
    [∀ p, IsDomain (T p)] [∀ p, IsDiscreteValuationRing (T p)]

theorem exists_maximal_pow {A : Type u} [CommRing A] [IsDomain A]
    [IsDiscreteValuationRing A] (I : Ideal A) (hi : I ≠ ⊥) :
    ∃ n : ℕ, maximalIdeal A ^ n = I := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible A
  obtain ⟨n, he⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible hi hπ
  exact ⟨n, by rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, he]⟩

variable (hinj : ∀ p, Function.Injective (algebraMap R (T p)))

include hinj in
theorem exists_single_factor [Finite (MaximalSpectrum S)] (J : Ideal R) (hj : J ≠ ⊥)
    (p : MaximalSpectrum S) (a : R) :
    ∃ w : S, algebraMap S (T p) w - algebraMap R (T p) a ∈ J.map (algebraMap R (T p)) ∧
      ∀ q ≠ p, algebraMap S (T q) w - 1 ∈ J.map (algebraMap R (T q)) := by
  classical
  choose n hn using fun q => exists_maximal_pow (J.map (algebraMap R (T q)))
    ((Ideal.map_eq_bot_iff_of_injective (hinj q)).not.mpr hj)
  let D := fun q : MaximalSpectrum S => q.asIdeal ^ n q
  have hd : Pairwise fun q r => IsCoprime (D q) (D r) := by
    intro q r h
    exact (Ideal.isCoprime_of_isMaximal (MaximalSpectrum.ext_iff.ne.mp h)).pow
  let v (q : MaximalSpectrum S) := if q = p then algebraMap R S a else 1
  obtain ⟨w, hw⟩ := Ideal.exists_forall_sub_mem_ideal (I := D) hd v
  have hq (q : MaximalSpectrum S) :
      algebraMap S (T q) w - algebraMap S (T q) (v q) ∈ J.map (algebraMap R (T q)) := by
    have e := Ideal.mem_map_of_mem (algebraMap S (T q)) (hw q)
    dsimp only [D] at e
    rw [Ideal.map_pow, IsLocalization.AtPrime.map_eq_maximalIdeal q.asIdeal (T q),
      hn, map_sub] at e
    exact e
  refine ⟨w, ?_, fun q h => ?_⟩
  · have e := hq p
    rw [show v p = algebraMap R S a from ite_eq_left rfl, ← IsScalarTower.algebraMap_apply] at e
    exact e
  · simpa only [v, ite_eq_right h, map_one] using hq q

variable [IsDomain R] [IsDiscreteValuationRing R] [Module.Finite R S] [Module.Free R S]

include hinj in
theorem norm_single_unramified (J : Ideal R) (hj : J ≠ ⊥)
    (p : MaximalSpectrum S) [IsLocalHom (algebraMap R (T p))]
    (hm : (maximalIdeal R).map (algebraMap R (T p)) = maximalIdeal (T p))
    (hs : Function.Surjective (ResidueField.map (algebraMap R (T p))))
    (w : S) (a : R)
    (ha : algebraMap S (T p) w - algebraMap R (T p) a ∈ J.map (algebraMap R (T p)))
    (hw : ∀ q ≠ p, algebraMap S (T q) w - 1 ∈ J.map (algebraMap R (T q))) :
    norm R w - a ∈ J := by
  have hJ : J.map (algebraMap R (T p)) ≠ ⊥ :=
    (Ideal.map_eq_bot_iff_of_injective (hinj p)).not.mpr hj
  obtain ⟨n, hn⟩ := exists_maximal_pow _ hJ
  refine norm_at_single_factor T J p ?_ ?_ w a ha hw
  · rw [← hn]
    exact Surface.exists_pointed_approximation (algebraMap R (T p)) hs hm n
  · have := (faithfulSMul_iff_algebraMap_injective R (T p)).mpr (hinj p)
    have := Module.FaithfullyFlat.of_flat_of_isLocalHom (A := R) (B := T p)
    intro r hr
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := T p) J]
    exact hr

end AlgebraicGeometry.RingMilnor.BranchNorm
