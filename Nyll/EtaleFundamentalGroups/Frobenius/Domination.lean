/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.SmoothFamily
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective

/-! # Transporting an action from a cover over an open subscheme -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {U Y : Scheme.{u}} [IsIntegral U] [IsIntegral Y]
    {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]

/-- A Frobenius action on a connected cover over a dense open determines an
action on every Galois cover it maps to over the ambient normal scheme. -/
theorem exists_fieldFrobenius_smul_of_dominating_cover [IsNormalIntegral Y]
    [IsLocallyNoetherian Y] (z : Spec (.of Ω) ⟶ Y) (j : U ⟶ Y) [IsOpenImmersion j]
    (y : Spec (.of L) ⟶ U) (V : FiniteEtale Y) [IsGalois V] (C : FiniteEtale U)
    (l : C.left ⟶ V.left) (hl : C.hom ≫ j = l ≫ V.hom)
    (h : ∀ g : π₁ᵉᵗ(y), ∃ a ∈ fieldFrobeniusElements y,
      ∃ v : (fiber y).obj C, a • v = g • v)
    (w : (fiber z).obj V) (g : π₁ᵉᵗ(z)) :
    ∃ a ∈ fieldFrobeniusElements z, a • w = g • w := by
  let s := (nonempty_fiber_iso (y ≫ j) z).some
  obtain ⟨g', rfl⟩ := s.conjAut.surjective.comp
    (fundamentalGroupHom_surjective_of_isOpenImmersion j y) g
  obtain ⟨a, ⟨E, _, _, x, hx⟩, v, hv⟩ := h g'
  let m : C ⟶ (pullback j).obj V :=
    MorphismProperty.Over.homMk (Limits.pullback.lift l C.hom hl.symm)
      (Limits.pullback.lift_snd _ _ _)
  have hm : a • (fiber y).map m v = g' • (fiber y).map m v :=
    (ConcreteCategory.congr_hom (a.asIso.hom.naturality m) v).trans
      ((congrArg ((fiber y).map m) hv).trans
        (ConcreteCategory.congr_hom (g'.asIso.hom.naturality m) v).symm)
  let t := (pullbackFiberIso j y).hom.app V ((fiber y).map m v)
  have ht : fundamentalGroupHom j y a • t = fundamentalGroupHom j y g' • t :=
    map_fibre_smul_eq j y V hm
  refine ⟨_, ((hx.map j).conjAut z s).mem, smul_eq_of_isGalois (b := s.hom.app V t) ?_ w⟩
  exact (conjAut_smul_fiber s _ t).trans ((congrArg (s.hom.app V) ht).trans
    (conjAut_smul_fiber s _ t).symm)

end AlgebraicGeometry.FiniteEtale
