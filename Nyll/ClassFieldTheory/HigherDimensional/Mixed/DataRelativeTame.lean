/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataNormalizedUnits
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeBoundary
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeMonodromy
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.RelativeVertical

/-! # Relative tameness of covering data via wild inertia at normalized boundary points -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

local notation "ξ₀" F:max => Spec.algebraMap F (SeparableClosure F)

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable {p} {D : SplittingRule X} {Y T : Scheme.{u}}
    {L Ω : Type u} [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]

open ProCGroups.Abelian

attribute [local instance] IsVariety.toIsIntegral

variable {k : Type u} [Field k] [Finite k] {R : Scheme.{u}}
    (q : X ⟶ Spec (.of k)) [LocallyOfFiniteType q] [IsSeparated q] [QuasiCompact q]
    (g : X ⟶ R)

/-- Wild inertia is trivial at every missing point of every normalized
closed curve with centre on the given base. The test uses the actual
étale fundamental group, including for nonabelian data. -/
def TameDatumOver (D : SplittingRule X) : Prop :=
  ∀ T : RelativeBoundary q g, let S := T.toPlace q g
    ∀ N : OpenNormalSubgroup π₁ᵉᵗ(S.point), (D.pull S.i).Fits N → S.inertia ≤ N.toSubgroup

variable (h : AbelianDatum p D) (d : R ⟶ Spec (.of k)) [IsCurve k d] [Smooth d]
    (hg : g ≫ d = q)

include hg h in
omit [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q] in
/-- On a vertical curve the whole completion lies over the base.
The characteristic-primary label therefore kills ordinary units. -/
theorem AbelianDatum.unramified_vertical (ht : TameDatumOver q g D)
    (C : Wiesend.ClosedCurve q) (hv : (Set.range (C.inclusion ≫ g)).Subsingleton) :
    UnramifiedLabel C.base ((D.primary (ringChar k)).pull C.inclusion) := by
  have := smoothOfRelativeDimension_one_of_isCurve k d
  obtain ⟨Y, r, j, b, _, _, _, _, hj, hb⟩ :=
    exists_vertical_curve_completion C.base d (C.inclusion ≫ g)
      (by rw [Category.assoc, hg, C.inclusion_base]) hv
  let t := specULiftZIsTerminal.from (Spec (.of k))
  have : IsFinite t := isFinite_fieldPoint (𝟙 _) t
  have : IsProper (b ≫ d ≫ t) := by
    rw [specULiftZIsTerminal.hom_ext (b ≫ d ≫ t) (r ≫ t)]
    infer_instance
  have := IsProper.of_comp b (d ≫ t)
  let y := C.normalized.genericExtensionMorphism (SeparableClosure C.normalized.functionField)
  let m := (exists_curveModel (C.inclusion ≫ p)
    (IsCurve.topologicalKrullDim_eq_one (f := C.base))).some
  obtain ⟨N, hn, ha⟩ := h.abelian_test m C.inclusion y
  have hℓ := CharP.prime_ringChar k
  let M := primaryKernel N ha hℓ
  have hm : ((D.primary (ringChar k)).pull C.inclusion).Fits M := by
    rw [SplittingRule.primary_pull]
    exact SplittingRule.Fits.primary hn ha hℓ
  have : IsCurve k (j ≫ r) := by rw [hj]; infer_instance
  have : SmoothOfRelativeDimension 1 (j ≫ r) := by rw [hj]; infer_instance
  obtain ⟨L, hL⟩ := CurveLabel.of_fits (j ≫ r) hm (primaryKernel_abelian N ha hℓ)
  apply UnramifiedLabel.change C.base (j ≫ r)
  have ho : IsOpen (L.label.ker : Set (CurveClasses (j ≫ r))) :=
    (isOpen_discrete {0}).preimage L.continuous
  have hw : curveWild (j ≫ r) ≤ L.label.ker := by
    apply curveWild_le_of_localPrincipal r j _ ho
    intro x
    by_cases hx : x.val ∈ Set.range j
    · rw [localPrincipal_eq_bot_of_mem r j x hx]
      exact bot_le
    let T : RelativeBoundary q g := ⟨C, Y, r, j, hj, b, hb, x, hx⟩
    let S := T.toPlace q g
    intro a ha'
    obtain ⟨γ, hγ, he⟩ := (S.inertia_iff (curveArtin (j ≫ r) y a).toMul).mpr ⟨a, ha', rfl⟩
    exact (hL a γ he).mpr (le_primaryKernel N ha hℓ (ht T N hn hγ))
  have hP : ((D.primary (ringChar k)).pull C.inclusion).HasPoints :=
    SplittingRule.Fits.hasPoints hm
  have hp : ((D.primary (ringChar k)).pull C.inclusion).IsPrimary (ringChar k) :=
    SplittingRule.IsPrimary.pull (SplittingRule.HasPoints.isPrimary h.points hℓ) _
  obtain ⟨m, hpow⟩ := L.primary_bound hℓ hP hp
  refine ⟨L, ?_⟩
  intro a ha'
  obtain ⟨n, hn, he⟩ := (curveWild_le_iff _ _ ho).mp hw a ha'
  have h₁ : n • L.label a = 0 := (map_nsmul L.label _ _).symm.trans he
  have hd := Nat.dvd_gcd (addOrderOf_dvd_of_nsmul_eq_zero h₁)
    (addOrderOf_dvd_of_nsmul_eq_zero (hpow a))
  rw [(hn.pow_right m).gcd_eq_one] at hd
  change L.label a = 0
  simpa only [one_smul] using addOrderOf_dvd_iff_nsmul_eq_zero.mp hd

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
