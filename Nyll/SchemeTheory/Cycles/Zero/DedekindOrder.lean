/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.LocalizedOrder
public import StacksFrontier.AlgebraicGeometry.Chow.ProjectiveLineDivisorDegree.SpecOrder
public import StacksFrontier.AlgebraicGeometry.Chow.ProperPushforwardPrincipal.OrdPreimmersion
public import Mathlib.AlgebraicGeometry.OrderOfVanishing.DVR

/-! # Comparing scheme orders with finite prime orders on Dedekind schemes -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory Stacks.Chow IsDedekindDomain

namespace AlgebraicGeometry

variable (R : CommRingCat.{u}) [IsDedekindDomain R] (K : Type u) [Field K]
    [Algebra R K] [IsFractionRing R K]

/-- The local-length order of a rational function on a Dedekind spectrum
is the negative log of the normalized adic valuation. -/
theorem ord_spec_dedekind (v : HeightOneSpectrum R) (f : K) :
    let x : Spec R := (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum R)
    (Spec R).ord ((specFunctionFieldEquiv R K).symm f) x = -WithZero.log (v.valuation K f) := by
  intro x
  let A := (Spec R).presheaf.stalk x
  let i : Localization.AtPrime v.asIdeal ≃+* A :=
    (Spec.stalkIso R x).commRingCatIsoToRingEquiv.symm
  let _ : Algebra R A :=
    (i.toRingHom.comp (algebraMap R (Localization.AtPrime v.asIdeal))).toAlgebra
  let a : Localization.AtPrime v.asIdeal ≃ₐ[R] A :=
    { i with
      map_smul' := by
        intro r y
        rw [Algebra.smul_def, Algebra.smul_def]
        exact i.map_mul _ y }
  have : IsLocalization.AtPrime A v.asIdeal :=
    IsLocalization.isLocalization_of_algEquiv v.asIdeal.primeCompl a
  have : IsDiscreteValuationRing A :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R v.ne_bot A
  have hx : Order.coheight x = 1 := Scheme.coheight_eq_one_of_isDiscreteValuationRing
  let e := (specFunctionFieldEquiv R K).symm
  have he (y : R) : e (algebraMap R K y) =
      algebraMap A (Spec R).functionField (algebraMap R A y) := by
    have hgerm : ((Spec R).presheaf.germ ⊤ x trivial).hom ((Scheme.ΓSpecIso R).inv y) =
        algebraMap R A y :=
      (congrArg (fun g : CommRingCat.of R ⟶ (Spec R).presheaf.stalk x => g.hom y)
        (Spec.algebraMap_stalkIso_inv (R := R) x)).symm
    rw [← hgerm]
    have hh : e (algebraMap R K y) = specAlgebraMap R y :=
      (specFunctionFieldEquiv R K).symm_apply_eq.mpr
        (specFunctionFieldEquiv_specAlgebraMap R K y).symm
    exact hh.trans ((Spec R).algebraMap_germ_eq_germToFunctionField
      (show x ∈ (⊤ : (Spec R).Opens) from trivial) ((Scheme.ΓSpecIso R).inv y)).symm
  rw [Scheme.ord_eq_ordHom_of_coheight_eq_one hx]
  change Multiplicative.toAdd (WithZero.unzeroD 1 (Ring.ordFrac A (e.toRingHom f))) = _
  rw [v.ordFrac_atPrime A e.toRingHom he, ← WithZero.log_inv]
  cases (v.valuation K f)⁻¹ <;> rfl

variable {X : Scheme.{u}} [IsIntegral X] (j : X ⟶ Spec R) [IsOpenImmersion j]

/-- A single identification of function fields for the entire open. -/
def dedekindFunctionFieldEquiv : K ≃+* X.functionField :=
  have : IsDominant j := ⟨j.isOpenMap.isOpen_range.dense (Set.range_nonempty j)⟩
  (specFunctionFieldEquiv R K).symm.trans (functionFieldEquivOfIsDominantOfIsPreimmersion j)

theorem ord_open_dedekind [IsLocallyNoetherian X] (v : HeightOneSpectrum R) (x : X)
    (hx : j x = (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum R)) (f : K) :
    X.ord (dedekindFunctionFieldEquiv R K j f) x = -WithZero.log (v.valuation K f) := by
  have : IsDominant j := ⟨j.isOpenMap.isOpen_range.dense (Set.range_nonempty j)⟩
  change X.ord (dominantFunctionFieldMap j ((specFunctionFieldEquiv R K).symm f)) x = _
  rw [ord_dominantFunctionFieldMap_of_isPreimmersion, show j.base x = _ from hx]
  exact ord_spec_dedekind R K v f

end AlgebraicGeometry
