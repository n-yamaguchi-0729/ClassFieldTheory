/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Inertia.Tame.BoundaryWildAbelianKernel
public import Nyll.EtaleFundamentalGroups.Inertia.SingleInertia
public import Nyll.EtaleFundamentalGroups.Inertia.TameLocalOrder

/-! # Inertia orders of curves modulo wild inertia -/

public section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open SchemeTheory NeronModelInfra EtaleFundamentalGroups.Inertia

namespace EtaleFundamentalGroups.Tame

attribute [local instance] normalizationCommAlgGaloisAction
  Scheme.Hom.isDominant_of_isOpenImmersion

variable (k F Ω : Type u) [Field k] [Finite k] [Field F] [Field Ω]
    [Algebra F Ω] [IsSepClosure F Ω]
    {X U : Scheme.{u}} [IsIntegral X] [IsIntegral U]
    (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (j : U ⟶ X) [IsOpenImmersion j]
    (p : Spec (.of F) ⟶ U) [IsDominant p] [IsPreimmersion p]

/-- Killing the wild subgroup at one boundary point gives prime-to-characteristic
order on every inertia element there, independently of the total quotient order. -/
theorem not_dvd_orderOf_of_absoluteWild
    (x : X) (hx : IsClosed ({x} : Set X))
    {D : Type v} [Group D] [TopologicalSpace D] [DiscreteTopology D] (χ : Gal(Ω/F) →ₜ* D)
    (hw : absoluteNormalizationWildImageAt k F Ω c j p x hx ≤ χ.toMonoidHom.ker)
    (σ : Gal(Ω/F)) (hσ : IsInertiaAt (p ≫ j) x σ) :
    ¬ringChar k ∣ orderOf (χ σ) := by
  let A := X.presheaf.stalk x
  have : IsDiscreteValuationRing A :=
    SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c x hx
  let : Algebra A F := genericFieldSourceStalkAlgebra (p ≫ j) x
  have : IsFractionRing A F := genericFieldSourceStalk_isFractionRing (p ≫ j) x
  let : Algebra A Ω := ((algebraMap F Ω).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F Ω := IsScalarTower.of_algebraMap_eq' rfl
  let : Algebra k A := stalkAlgebra c x
  have hp : Fact (ringChar k).Prime := ⟨CharP.prime_ringChar k⟩
  have : CharP (IsLocalRing.ResidueField A) (ringChar k) :=
    CharP.of_ringHom_of_ne_zero
      ((IsLocalRing.residue A).comp (algebraMap k A)) (ringChar k) hp.out.ne_zero
  obtain ⟨Q, hQ, hs⟩ := hσ
  let q : MaximalSpectrum (normalizationCommAlgCat A Ω) := ⟨Q, hQ⟩
  have : q.asIdeal.IsMaximal := q.isMaximal
  refine not_dvd_orderOf_of_kills_wild (A := A) (K := F) (L := Ω) q.asIdeal (ringChar k)
    χ ?_ σ hs
  unfold absoluteNormalizationWildImageAt at hw
  exact iSup_le_iff.mp hw q

end EtaleFundamentalGroups.Tame
