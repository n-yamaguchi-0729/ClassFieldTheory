/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceBoundChartPower
public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.ModulusOrder
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! # Uniform bounds on the orders of trace equations at curve points

A finite cover by principal opens has radical equal to the reduced
boundary ideal. A fixed power containment on the affine chart then
selects an equation of controlled order on every curve through the chart.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped TensorProduct

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open KatoSaito IsLocalRing

variable {X Y C : Scheme.{u}} {U V : X.Opens} (p : Y ⟶ U.toScheme)

/-- Equations of principal opens covering the interior cut out exactly
the reduced boundary after taking the radical. -/
theorem boundary_ideal_eq_radical (hV : IsAffineOpen V) (s : Finset Γ(X, V))
    (hs : (⨆ f ∈ s, X.basicOpen f) = U ⊓ V) :
    (Scheme.IdealSheafData.vanishingIdeal U.compl).ideal ⟨V, hV⟩ =
      (Ideal.span (s : Set Γ(X, V))).radical := by
  change PrimeSpectrum.vanishingIdeal (hV.fromSpec ⁻¹' (U.compl : Set X)) = _
  rw [← PrimeSpectrum.vanishingIdeal_zeroLocus_eq_radical, PrimeSpectrum.zeroLocus_span]
  congr 1
  ext x
  have hv : hV.fromSpec x ∈ V := by
    rw [← SetLike.mem_coe, ← hV.range_fromSpec]
    exact ⟨x, rfl⟩
  have hb (f : Γ(X, V)) : hV.fromSpec x ∈ X.basicOpen f ↔ f ∉ x.asIdeal := by
    change x ∈ hV.fromSpec ⁻¹ᵁ X.basicOpen f ↔ _
    rw [hV.fromSpec_preimage_basicOpen]
    rfl
  change hV.fromSpec x ∉ U ↔ _
  rw [PrimeSpectrum.mem_zeroLocus]
  constructor
  · intro hx f hf
    by_contra hn
    have h : hV.fromSpec x ∈ ⨆ f ∈ s, X.basicOpen f :=
      Opens.mem_iSup.mpr ⟨f, Opens.mem_iSup.mpr ⟨hf, (hb f).mpr hn⟩⟩
    rw [hs] at h
    exact hx h.1
  · intro hx hu
    have h : hV.fromSpec x ∈ U ⊓ V := ⟨hu, hv⟩
    rw [← hs] at h
    obtain ⟨f, hf⟩ := Opens.mem_iSup.mp h
    obtain ⟨hfs, hf⟩ := Opens.mem_iSup.mp hf
    exact (hb f).mp hf (hx hfs)

/-- A single affine chart admits both a uniform trace exponent and a
uniform comparison to a power of its boundary ideal. -/
theorem exists_affine_trace_bound [IsNoetherian X] [IsFiniteEtale p] [Surjective p]
    (hV : IsAffineOpen V) :
    ∃ (s : Finset Γ(X, V)) (N m : ℕ),
      (∀ f ∈ s, TraceChart p f ∧ HasIntegralTrace p f N) ∧
      (⨆ f ∈ s, X.basicOpen f) = U ⊓ V ∧
      (Scheme.IdealSheafData.vanishingIdeal U.compl).ideal ⟨V, hV⟩ ^ m ≤
        Ideal.span (s : Set Γ(X, V)) := by
  obtain ⟨s, N, hs, he⟩ := exists_trace_cover p hV inf_le_left inf_le_right
    (NoetherianSpace.isCompact _)
  have := IsLocallyNoetherian.component_noetherian (⟨V, hV⟩ : X.affineOpens)
  obtain ⟨m, hm⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (boundary_ideal_eq_radical hV s he).le (Ideal.fg_of_isNoetherianRing _)
  exact ⟨s, N, m, hs, he, hm⟩

/-- Evaluation of an ambient regular function in the stalk of a curve. -/
def traceGerm (g : C ⟶ X) (x : C) (hx : g x ∈ V) :
    Γ(X, V) →+* C.presheaf.stalk x :=
  (g.stalkMap x).hom.comp (X.presheaf.germ V (g x) hx).hom

variable [IsIntegral C] (U) (W : C.Opens) (g : C ⟶ X)
    (hg : g ⁻¹ᵁ U = W) (hW : (W : Set C).Nonempty)
    (x : C) [IsDiscreteValuationRing (C.presheaf.stalk x)]

/-- The ideal used to compute the intersection multiplicity is generated
by the images of the affine boundary ideal in the curve stalk. -/
theorem map_boundary_ideal_traceGerm (hV : IsAffineOpen V) (hx : g x ∈ V) :
    ((Scheme.IdealSheafData.vanishingIdeal U.compl).ideal ⟨V, hV⟩).map
      (traceGerm g x hx) =
    maximalIdeal (C.presheaf.stalk x) ^
      (curveModulus U W g hg (boundaryPower U 0)).orderAt hW x := by
  rw [← Modulus.stalkIdeal_orderAt]
  let J := Scheme.IdealSheafData.vanishingIdeal U.compl
  change (J.ideal ⟨V, hV⟩).map _ = ((J ^ 1).comap g).stalkIdeal x
  rw [pow_one, Scheme.IdealSheafData.stalkIdeal_comap,
    J.stalkIdeal_eq_map_ideal (g x) ⟨V, hV⟩ hx, Ideal.map_map]
  rfl

/-- At each curve point some equation has order at most the fixed
multiple of the intersection multiplicity with the reduced boundary. -/
theorem exists_traceGerm_notMem (hV : IsAffineOpen V) (hx : g x ∈ V)
    (s : Finset Γ(X, V)) {m : ℕ}
    (hm : (Scheme.IdealSheafData.vanishingIdeal U.compl).ideal ⟨V, hV⟩ ^ m ≤
      Ideal.span (s : Set Γ(X, V))) :
    ∃ f ∈ s, traceGerm g x hx f ∉ maximalIdeal (C.presheaf.stalk x) ^
      (m * (curveModulus U W g hg (boundaryPower U 0)).orderAt hW x + 1) := by
  let R := C.presheaf.stalk x
  let r := (curveModulus U W g hg (boundaryPower U 0)).orderAt hW x
  by_contra hn
  have hs : (Ideal.span (s : Set Γ(X, V))).map (traceGerm g x hx) ≤
      maximalIdeal R ^ (m * r + 1) := by
    rw [Ideal.map_le_iff_le_comap, Ideal.span_le]
    exact fun f hf => not_not.mp fun h => hn ⟨f, hf, h⟩
  have he := (Ideal.map_mono (f := traceGerm g x hx) hm).trans hs
  rw [Ideal.map_pow, map_boundary_ideal_traceGerm U W g hg hW x hV hx, ← pow_mul,
    Nat.mul_comm _ m] at he
  exact (Ideal.pow_succ_lt_pow (IsDiscreteValuationRing.not_a_field R) (m * r)).not_ge he

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
