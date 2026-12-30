/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveTameness
import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SplitFibre
import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.TameExponent
import Nyll.EtaleFundamentalGroups.Tame.Exponent

/-! # Inverting the exponent on the base kills wild inertia at all places with centre -/

public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale EtaleFundamentalGroups

variable {R T : Scheme.{u}} [IsIntegral T] (g : T ⟶ R) {n : ℕ}

omit [IsIntegral T] in
private theorem notMem_centre (K : Type u) [Field K] [NumberField K]
    (j : T ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j]
    (hu : IsUnit (n : Γ(R, ⊤))) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K))
    (hv : Arithmetic.HasCentre K j g v) : (n : 𝓞 K) ∉ v.asIdeal := by
  obtain ⟨U, _, b, _, _, hv⟩ := hv
  let t : U.toScheme := ⟨_, hv⟩
  let E := U.toScheme.residueField t
  let e := U.toScheme.fromSpecResidueField t
  let r := Spec.preimage (e ≫ U.ι)
  have hr : Spec.map r (genericPoint _) = U.ι t := by
    rw [show Spec.map r = _ from Spec.map_preimage (e ≫ U.ι), Scheme.Hom.comp_apply,
      Scheme.fromSpecResidueField_apply]
  have he : IsUnit (n : E) := isUnit_field_of_global hu (e ≫ b)
  change (n : 𝓞 K) ∉ (U.ι t).asIdeal
  rw [← hr]
  change r n ∉ (genericPoint (Spec E)).asIdeal
  rw [show r n = (n : E) from map_natCast r.hom n]
  exact Ideal.notMem_of_isUnit _ he

/-- Uniformly for vertical and horizontal curves: a finite quotient
of exponent invertible on the base is relatively tame. -/
theorem CurveModel.tameStabilizer_of_exponent (m : CurveModel T)
    (N : OpenNormalSubgroup π₁ᵉᵗ(m.generic)) (hu : IsUnit (n : Γ(R, ⊤)))
    (he : ∀ γ : π₁ᵉᵗ(m.generic), γ ^ n ∈ N) :
    m.TameStabilizer g N.toSubgroup := by
  cases m with
  | vertical v c =>
    let e := T.fromSpecResidueField (genericPoint T)
    have h : (n : PrimeField v) ≠ 0 := by
      intro hn
      have ha := congrArg (Spec.preimage (e ≫ c)).hom hn
      rw [map_natCast, map_zero] at ha
      exact (isUnit_field_of_global hu (e ≫ g)).ne_zero ha
    intro γ hγ
    obtain ⟨D, _, d, _, _, i, _, _, hi⟩ := hγ
    exact Tame.tameProjection_ker_le_of_exponent d i _ N h he hi
  | horizontal K j =>
    intro v hv
    let f := fieldSourceAbsoluteGaloisHom K (SeparableClosure K) (Arithmetic.genericSource K j)
    have : (N.toSubgroup.comap f.toMonoidHom).Normal := N.isNormal'.comap _
    refine Arithmetic.tameAt_of_exponent K v (N.toSubgroup.comap f.toMonoidHom)
      (N.toOpenSubgroup.isOpen.preimage f.continuous) (notMem_centre g K j hu v hv) ?_
    intro σ
    change f (σ ^ n) ∈ N
    rw [map_pow]
    exact he _

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
