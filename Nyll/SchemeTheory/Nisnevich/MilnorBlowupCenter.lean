/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupDominance

/-! # Centers of birational discrete valuations on a normalized curve -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow Polynomial

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

section Localize

variable {A V : Type u} [CommRing A] [CommRing V] [IsLocalRing V]
    (f : A →+* V) (P : Ideal A) [P.IsPrime]
    (hP : P = (maximalIdeal V).comap f)

include hP in
theorem exists_localization_map :
    ∃ g : Localization.AtPrime P →+* V, IsLocalHom g ∧
      ∀ a, g (algebraMap A (Localization.AtPrime P) a) = f a := by
  have hu (y : P.primeCompl) : IsUnit (f y) := by
    by_contra h
    exact y.property ((SetLike.ext_iff.mp hP y.val).mpr (mem_nonunits_iff.mpr h))
  let g : Localization.AtPrime P →+* V := IsLocalization.lift hu
  have e (a : A) : g (algebraMap A (Localization.AtPrime P) a) = f a :=
    IsLocalization.lift_eq _ _
  refine ⟨g, IsLocalHom.mk fun z hz => ?_, e⟩
  obtain ⟨x, y, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl z
  rw [IsLocalization.AtPrime.isUnit_mk'_iff _ P]
  intro h
  have ht := hz.mul (hu y)
  rw [← e, ← map_mul, IsLocalization.mk'_spec, e] at ht
  exact (mem_nonunits_iff.mp ((SetLike.ext_iff.mp hP x).mp h : f x ∈ maximalIdeal V)) ht

end Localize

variable [IsLocalRing R] (F : Type u) [Field F] [Algebra R F] [IsFractionRing R F]
    (hd : ringKrullDim R = 1) {V : Type u} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    (f : R →+* V) [IsLocalHom f]

local notation "B" => integralClosure R F

omit [IsDomain R] [IsNoetherianRing R] [IsFractionRing R F] in
theorem integral_center_maximal (j : (B) →+* V)
    (he : ∀ r, j (algebraMap R (B) r) = f r) : ((maximalIdeal V).comap j).IsMaximal := by
  refine Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (algebraMap R (B))
    (show (algebraMap R (B)).IsIntegral from fun x => Algebra.IsIntegral.isIntegral x)
    _ ?_
  have e : ((maximalIdeal V).comap j).comap (algebraMap R (B)) = maximalIdeal R := by
    rw [Ideal.comap_comap, show j.comp (algebraMap R (B)) = f from RingHom.ext he,
      maximalIdeal_comap]
  rw [e]
  infer_instance

omit [IsNoetherianRing R] [IsLocalRing R] [IsLocalHom f] in
theorem center_eq (hi : Function.Injective f)
    (m l : MaximalSpectrum ↥(integralClosure R F))
    (e : Localization.AtPrime m.asIdeal ≃+* V) (w : Localization.AtPrime l.asIdeal ≃+* V)
    (he : ∀ r, e (algebraMap R _ r) = f r) (hw : ∀ r, w (algebraMap R _ r) = f r) : m = l := by
  let u := e.toRingHom.comp (algebraMap (B) _)
  let v := w.toRingHom.comp (algebraMap (B) _)
  have ku (r : R) : u (algebraMap R (B) r) = f r := by
    rw [← he r, IsScalarTower.algebraMap_apply R (B) (Localization.AtPrime m.asIdeal)]
    rfl
  have kv (r : R) : v (algebraMap R (B) r) = f r := by
    rw [← hw r, IsScalarTower.algebraMap_apply R (B) (Localization.AtPrime l.asIdeal)]
    rfl
  have := integralClosure.isFractionRing_of_finite_extension (A := R) F F
  have eq : u = v := by
    refine clears_eq (clears_of_fraction (F := F)) ?_ (fun r => (ku r).trans (kv r).symm)
    intro r hr
    rw [ku, map_ne_zero_iff _ hi]
    exact fun h => hr (by rw [h, map_zero])
  have : IsLocalHom e.toRingHom := IsLocalHom.of_surjective _ e.surjective
  have : IsLocalHom w.toRingHom := IsLocalHom.of_surjective _ w.surjective
  have h₁ : (maximalIdeal V).comap u = m.asIdeal := by
    unfold u
    rw [← Ideal.comap_comap, maximalIdeal_comap]
    exact IsLocalization.AtPrime.under_maximalIdeal _ _
  have h₂ : (maximalIdeal V).comap v = l.asIdeal := by
    unfold v
    rw [← Ideal.comap_comap, maximalIdeal_comap]
    exact IsLocalization.AtPrime.under_maximalIdeal _ _
  exact MaximalSpectrum.ext (h₁.symm.trans ((congrArg (maximalIdeal V).comap eq).trans h₂))

include hd in
/-- Each discrete valuation centered on the curve and with the same fraction field
is the local ring at exactly one point of the normalization. -/
theorem exists_unique_center (hi : Function.Injective f) (hc : Clears f ⊥) :
    ∃! m : MaximalSpectrum ↥(integralClosure R F),
      ∃ e : Localization.AtPrime m.asIdeal ≃+* V, ∀ r, e (algebraMap R _ r) = f r := by
  obtain ⟨j, hj, e⟩ := exists_normalization_map F f hi
  let m : MaximalSpectrum ↥(B) := ⟨_, integral_center_maximal F f j e⟩
  obtain ⟨g, hg, ge⟩ := exists_localization_map j m.asIdeal rfl
  have he (r : R) : g (algebraMap R _ r) = f r := by
    rw [IsScalarTower.algebraMap_apply R (B) (Localization.AtPrime m.asIdeal), ge, e]
  have gi : Function.Injective g := by
    refine IsLocalization.injective_of_map_algebraMap_zero (M := m.asIdeal.primeCompl)
      _ g (fun b hb => ?_)
    rw [ge, map_eq_zero_iff _ hj] at hb
    rw [hb, map_zero]
  have : IsDiscreteValuationRing (Localization.AtPrime m.asIdeal) :=
    (normalizationDvrFamily R F hd).isDiscreteValuationRing m
  have gs : Function.Surjective g := surjective_of_clears
    (clears_extension (f := algebraMap R _) hc he)
  let u := RingEquiv.ofBijective g ⟨gi, gs⟩
  exact ⟨m, ⟨u, he⟩, fun l ⟨w, hw⟩ => center_eq F f hi l m w u hw he⟩

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup
