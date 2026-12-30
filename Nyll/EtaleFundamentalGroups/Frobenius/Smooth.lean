/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.GeometricChart
public import Nyll.EtaleFundamentalGroups.Frobenius.CurveFamily
import Nyll.EtaleFundamentalGroups.GeometricFiber.ProjectiveLine
import Nyll.EtaleFundamentalGroups.GeometricFiber.ConnectedPullbacks
import Nyll.SchemeTheory.Morphisms.GeometricallyIntegralPoint
import Nyll.SchemeTheory.Morphisms.SmoothDimensionCharts
import Nyll.SchemeTheory.Morphisms.ClosedPointResidue
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension

/-! # Frobenius density on smooth varieties over finite fields

Shrink to a smooth family of curves. For each finite Galois cover of
the total space, pass to a component with geometrically integral fibres
over a finite étale cover of a smaller open of the base. Induction on
the base and Chebotarev on the fibres then determine the action.
-/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open AlgebraicGeometry.ProjSpace AlgebraicCurve
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

attribute [local instance] MvPolynomial.gradedAlgebra
  Stacks.AlgebraicGeometry.ProjPolyChart.isIntegral_proj

private def SmoothDensity (n : ℕ) : Prop :=
  ∀ {F : Type u} [Field F] [Finite F] {T : Scheme.{u}} [IsIntegral T]
    (p : T ⟶ Spec (.of F)) [SmoothOfRelativeDimension n p]
    {L : Type u} [Field L] [IsSepClosed L] (z : Spec (.of L) ⟶ T),
      Dense (fieldFrobeniusElements z)

private theorem smoothDensity_zero : SmoothDensity.{u} 0 := by
  intro k _ _ X _ p _ L _ _ z
  have : Smooth p := SmoothOfRelativeDimension.smooth 0 p
  have hd := topologicalKrullDim_eq_of_smoothOfRelativeDimension p 0
  rw [Nat.cast_zero] at hd
  have : Subsingleton X := X.subsingleton_of_topologicalKrullDim_le_zero hd.le
  let x := Classical.arbitrary X
  let K := X.residueField x
  let i := X.fromSpecResidueField x
  have hc : IsClosed ({x} : Set X) := isClosed_singleton
  have : Finite K := p.finite_residueField_of_closed ⟨x, hc⟩
  have : IsClosedImmersion i := isClosed_singleton_iff_isClosedImmersion.mp hc
  have : Surjective i := ⟨fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  have := isIso_of_isClosedImmersion_of_surjective i
  have := LocallyOfFiniteType.isLocallyNoetherian p
  have := Smooth.isNormalIntegral_of_isIntegral p
  let P := Proj (MvPolynomial.homogeneousSubmodule (Fin 2) K)
  let y := P.genericExtensionMorphism (AlgebraicClosure P.functionField)
  have := projectiveLine_smoothOfRelativeDimension K
  have h := dense_fieldFrobeniusElements_of_surjective (π K 1) y
    (fundamentalGroupHom_bijective_projectiveLine K y).2
    (dense_fieldFrobeniusElements_curve (π K 1) y) (y ≫ π K 1)
  exact dense_fieldFrobeniusElements_of_surjective i _
    (fundamentalGroupHom_surjective_of_isOpenImmersion i _) h z

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {W Y : Scheme.{u}} [IsIntegral W] [IsIntegral Y]

private theorem smoothDensity_family {n : ℕ} (ih : SmoothDensity.{u} n)
    (p : W ⟶ Spec (.of k)) [SmoothOfRelativeDimension n p]
    (r : Y ⟶ W) [SmoothOfRelativeDimension 1 r] [IsSeparated r] [QuasiCompact r]
    [GeometricallyIntegral r] (z : Spec (.of Ω) ⟶ Y) : Dense (fieldFrobeniusElements z) := by
  have : Smooth p := SmoothOfRelativeDimension.smooth n p
  have : Smooth r := SmoothOfRelativeDimension.smooth 1 r
  have : IsLocallyNoetherian Y := LocallyOfFiniteType.isLocallyNoetherian (r ≫ p)
  have : IsNormalIntegral Y := Smooth.isNormalIntegral_of_isIntegral (r ≫ p)
  apply dense_fieldFrobeniusElements_of_smul
  intro V _ w g
  have : ConnectedSpace V.left := connectedSpace_left_of_isConnected V
  have : IsFiniteEtale V.hom := V.prop
  obtain ⟨A, hA, ha, B, b, C, c, d, l, _, _, _, _, _, _, _, _, hd, hc, hl⟩ :=
    exists_finiteEtale_curve_component (V := V.left) p r V.hom
  have : Nonempty A.toScheme := hA.to_subtype
  have : IsAffine A.toScheme := ha
  have : IsIntegral A.toScheme := isIntegral_of_isOpenImmersion A.ι
  have : Nonempty (r ⁻¹ᵁ A).toScheme := ⟨c (Classical.arbitrary C)⟩
  have : IsIntegral (r ⁻¹ᵁ A).toScheme := isIntegral_of_isOpenImmersion (r ⁻¹ᵁ A).ι
  have : IsFiniteEtale b := ⟨⟩
  have : IsFiniteEtale c := ⟨⟩
  have : ConnectedSpace (FiniteEtale.mk c).left := inferInstanceAs (ConnectedSpace C)
  have : @GeometricallyIntegral (FiniteEtale.mk c).left (FiniteEtale.mk b).left d := hd
  let y := (r ⁻¹ᵁ A).toScheme.algClosedPointHom (Classical.arbitrary _)
  have : SmoothOfRelativeDimension n (A.ι ≫ p) :=
    by simpa only [zero_add] using smoothOfRelativeDimension_comp 0 n A.ι p
  have : SmoothOfRelativeDimension 1 (r ∣_ A) :=
    MorphismProperty.of_isPullback
      (P := fun {D F : Scheme.{u}} (f : D ⟶ F) ↦ SmoothOfRelativeDimension 1 f)
      (isPullback_morphismRestrict r A).flip inferInstance
  refine exists_fieldFrobenius_smul_of_dominating_cover z (r ⁻¹ᵁ A).ι y V
    (FiniteEtale.mk c) l hl ?_ w g
  intro g'
  refine exists_fieldFrobenius_action_of_fibres (r ∣_ A) y
    (ih (A.ι ≫ p) _) ?_
    (FiniteEtale.mk c) (FiniteEtale.mk b) d hc g'
  intro E _ _ x _ L _ _ t
  exact dense_fieldFrobeniusElements_curve (Limits.pullback.snd (r ∣_ A) x) t

private theorem smoothDensity (n : ℕ) : SmoothDensity.{u} n := by
  induction n with
  | zero => exact smoothDensity_zero
  | succ n ih =>
    intro F _ _ X _ p _ L _ _ z
    have : Smooth p := SmoothOfRelativeDimension.smooth (n + 1) _
    have := LocallyOfFiniteType.isLocallyNoetherian p
    have := Smooth.isNormalIntegral_of_isIntegral p
    obtain ⟨U, S, j, m, q, _, _, _, _, _, _, _, _, _⟩ := exists_geometric_curve_chart p n
    let v := U.algClosedPointHom (Classical.arbitrary U)
    exact dense_fieldFrobeniusElements_of_surjective j v
      (fundamentalGroupHom_surjective_of_isOpenImmersion j v)
      (smoothDensity_family ih q m v) z

/-- Nonabelian Frobenius density in arbitrary dimension. Neither a
compactification nor a hypothesis on the field of constants is needed. -/
theorem dense_fieldFrobeniusElements_smooth (p : Y ⟶ Spec (.of k)) [Smooth p]
    (z : Spec (.of Ω) ⟶ Y) : Dense (fieldFrobeniusElements z) := by
  obtain ⟨n, _⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace p
  exact smoothDensity n p z

end AlgebraicGeometry.FiniteEtale
