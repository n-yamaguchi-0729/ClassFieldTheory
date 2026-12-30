/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.FrobeniusIteration
public import Nyll.SchemeTheory.Morphisms.GenericNormalization
public import Nyll.SchemeTheory.Morphisms.SmoothGenericOpen
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic

/-! # A generically smooth proper model obtained by Frobenius base change -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X S : Scheme.{u}} [IsIntegral S]
    (r : S ⟶ Spec (.of k)) [LocallyOfFiniteType r]
    (p : X ⟶ S) [IsProper p]

/-- Normalization commutes with passage to the generic fibre. If the
normalized generic fibre is smooth, shrink the base to get smoothness
of the whole normalized family. -/
theorem exists_smooth_open_of_smooth_generic_normalization
    (h : let η := genericPoint S
         let q := pullback.snd p (S.fromSpecResidueField η)
         Smooth (normalizationOverField (S.residueField η) q ≫ q)) :
    ∃ U : S.Opens, genericPoint S ∈ U ∧ IsAffineOpen U ∧
      Smooth (pullback.snd (normalizationOverField k (p ≫ r) ≫ p) U.ι) := by
  have := LocallyOfFiniteType.isLocallyNoetherian r
  let η := genericPoint S
  let q := pullback.snd p (S.fromSpecResidueField η)
  let a := pullback.fst p (S.fromSpecResidueField η)
  let ν := normalizationOverField k (p ≫ r)
  have : IsFinite ν := isFinite_normalizationOverField k (p ≫ r)
  have hn : IsNormal (pullback ν a) := by
    have : IsNormal (normalizationSchemeOverField k (p ≫ r)) :=
      Scheme.isNormal_normalizationScheme X _
    have : IsNormal (pullback (ν ≫ p) (S.fromSpecResidueField η)) :=
      isNormal_of_flat_preimmersion (pullback.fst (ν ≫ p) (S.fromSpecResidueField η))
    exact isNormal_of_iso (pullbackRightPullbackFstIso p (S.fromSpecResidueField η) ν)
  have hν := isPullback_normalizationSchemeMap_of_flat_preimmersion a
    (finite_irreducibleComponents_of_locallyOfFiniteType k (p ≫ r)) hn
  have hq : IsPullback a q p (S.fromSpecResidueField η) := .of_hasPullback _ _
  have : Smooth (normalizationOverField (S.residueField η) q ≫ q) := h
  exact exists_smooth_open_of_generic_square (ν ≫ p) _
    (normalizationOverField (S.residueField η) q ≫ q) (hν.paste_vert hq)

variable [Fintype k]

/-- Any proper family with generic fibre of dimension at most one admits
a generically smooth normalization after a Frobenius base change. The
base itself is preserved. -/
theorem exists_frobenius_normalized_family
    (hd : topologicalKrullDim (p.fiber (genericPoint S)) ≤ 1) :
    ∃ n : ℕ, let f := pullback.snd p (r.frobeniusPower n)
             ∃ U : S.Opens, genericPoint S ∈ U ∧ IsAffineOpen U ∧
               Smooth (pullback.snd (normalizationOverField k (f ≫ r) ≫ f) U.ι) := by
  let η := genericPoint S
  let K := (S.residueField η : Type u)
  let w := S.fromSpecResidueField η
  let : Algebra k K := (Spec.preimage (w ≫ r)).hom.toAlgebra
  obtain ⟨n, hn⟩ :=
    exists_smooth_normalization_frobenius k K (pullback.snd p (S.fromSpecResidueField η)) hd
  refine ⟨n, ?_⟩
  intro f
  apply exists_smooth_open_of_smooth_generic_normalization r f
  have hs := (IsPullback.of_hasPullback f w).paste_horiz
    (IsPullback.of_hasPullback p (r.frobeniusPower n))
  rw [← Scheme.Hom.frobeniusPower_naturality (w ≫ r) r w,
    Scheme.Hom.frobeniusPower_spec K] at hs
  exact hn _ _ (hs.of_right' (IsPullback.of_hasPullback p w))

end AlgebraicGeometry
