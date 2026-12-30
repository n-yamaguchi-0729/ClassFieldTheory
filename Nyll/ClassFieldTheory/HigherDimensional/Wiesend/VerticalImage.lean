/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.PrimeToCharacteristic
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.MapReciprocity
public import Nyll.ProCGroups.Abelian.PrimarySeparation
import Nyll.SchemeTheory.LocalGeometry.SmoothGenericNormal

/-! # Open abelian image of a section modulo vertical ramification -/

@[expose] public section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω L : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    [Field L] [IsSepClosed L] {X S A Y Z : Scheme.{u}}
    {B : Type v} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B]
    [IsIntegral X] (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    [IsSeparated p] (z : Spec (.of Ω) ⟶ X) (g : X ⟶ Z)
    (F : TopologicalAbelianization π₁ᵉᵗ(z) →ₜ* B)

local notation "CharGroup" => AddCircle (1 : ℚ)

/-- Every characteristic-primary character coming from the target is
unramified at infinity on the vertical test curves. -/
def VerticalTarget : Prop :=
  ∀ χ : Additive B →+ CharGroup, IsPrimaryCharacter (ringChar k) χ →
    @Continuous (Additive B) CharGroup _ ⊥ χ →
    VerticalUnits p ((χ.comp F.toMonoidHom.toAdditive).comp (reciprocity p z)) g

omit [IsTopologicalGroup B] in
/-- The vertical restriction is stable under changing the base and
the total space at the same time. -/
theorem VerticalTarget.comp (h : VerticalTarget p z g F) [IsIntegral A]
    (q : A ⟶ Spec (.of k)) [LocallyOfFiniteType q] [IsSeparated q] [QuasiCompact q]
    (i : A ⟶ X) [LocallyOfFiniteType i] (hi : i ≫ p = q)
    (a : Spec (.of L) ⟶ A) (l : A ⟶ S) (b : S ⟶ Z) (he : i ≫ g = l ≫ b) :
    VerticalTarget q a l (F.comp (abelianFundamentalGroupHom a i z)) := by
  intro χ hp hc
  let : TopologicalSpace CharGroup := ⊥
  have : DiscreteTopology CharGroup := ⟨rfl⟩
  let θ := (χ.comp F.toMonoidHom.toAdditive).comp (reciprocity p z)
  have ht : Continuous θ := (hc.comp F.continuous).comp (continuous_reciprocity p z)
  have hh : (χ.comp (F.comp (abelianFundamentalGroupHom a i z)).toMonoidHom.toAdditive).comp
      (reciprocity q a) = θ.comp (mapClasses q p i hi) := by
    apply AddMonoidHom.ext
    intro x
    exact congrArg (fun y => χ (Additive.ofMul (F y)))
      (reciprocity_mapClasses q p i hi a z x)
  rw [hh]
  intro C c
  exact VerticalUnits.comp p θ ht q i hi (h χ hp hc) l b he c

variable [T2Space B] [CompactSpace B] [TotallyDisconnectedSpace B]
    [IsIntegral A] [IsIntegral S]
    (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated r] [QuasiCompact r]
    (f : Y ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ Y) [IsOpenImmersion j] [QuasiCompact j] (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 S)
    (a : Spec (.of Ω) ⟶ A) (b : Spec (.of L) ⟶ S)

include hs in
/-- An open abelian image of the total space gives an open image
of the section. At the characteristic use simultaneous trivialization
on the open family. All other primes use the absolute tame theorem. -/
theorem isOpen_vertical_section (G : TopologicalAbelianization π₁ᵉᵗ(a) →ₜ* B)
    (ho : IsOpen (Set.range G)) (h : VerticalTarget (j ≫ f ≫ r) a (j ≫ f) G) :
    IsOpen (Set.range (G.comp (abelianFundamentalGroupHom b s a))) := by
  let : TopologicalSpace CharGroup := ⊥
  have : DiscreteTopology CharGroup := ⟨rfl⟩
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : T2Space (Additive B) := inferInstanceAs (T2Space B)
  have : TotallyDisconnectedSpace (Additive B) := inferInstanceAs (TotallyDisconnectedSpace B)
  have := LocallyOfFiniteType.isLocallyNoetherian (j ≫ f ≫ r)
  have := Smooth.isNormalIntegral_of_isIntegral (j ≫ f ≫ r)
  obtain ⟨D, e, _, _, _, hu⟩ :=
    uniformVertical_primary r f j s hs isAddTorsion_rationalCircle (CharP.prime_ringChar k)
  let y := D.algClosedPointHom (Classical.arbitrary D)
  let U : OpenAddSubgroup (Additive (TopologicalAbelianization π₁ᵉᵗ(a))) :=
    ⟨(abelianFundamentalGroupHom y e a).toMonoidHom.toAdditive.range,
      isOpen_abelian_range_etale y a e⟩
  have := LocallyOfFiniteType.jacobsonSpace r
  obtain ⟨x, _, hx⟩ := nonempty_inter_closedPoints (Set.univ_nonempty (α := S))
    isClosed_univ.isLocallyClosed
  have := r.finite_residueField_of_closed ⟨x, hx⟩
  let w : Spec (.of (S.residueField x)) ⟶ S := S.fromSpecResidueField x
  obtain ⟨V, hv⟩ := exists_open_primeTo (T := CharGroup) (j ≫ f ≫ r) a (w ≫ s)
  let u := G.toMonoidHom.toAdditive
  let H := (G.comp (abelianFundamentalGroupHom b s a)).toMonoidHom.toAdditive.range
  have hh : IsClosed (H : Set (Additive B)) :=
    (isCompact_range (G.comp (abelianFundamentalGroupHom b s a)).continuous).isClosed
  apply isOpen_of_primary_annihilation H hh (ringChar k) _ _
    (isOpen_map_of_open_range u G.continuous ho U) (isOpen_map_of_open_range u G.continuous ho V)
  intro ℓ hℓ χ hp hc hk
  let ψ := χ.comp u
  have hψ : Continuous ψ := hc.comp G.continuous
  have hz {E : Type u} [Field E] [Finite E] (v : Spec (.of E) ⟶ S) :
      ψ (Additive.ofMul (fieldPointFrobenius a (v ≫ s))) = 0 := by
    rw [← fieldPointFrobenius_map b v s a]
    exact hk (show _ ∈ H from ⟨Additive.ofMul (fieldPointFrobenius b v), rfl⟩)
  split
  next he =>
    subst ℓ
    apply AddSubgroup.map_le_iff_le_comap.mpr
    apply vanishes_on_abelian_image (e ≫ j ≫ f ≫ r) e y a ψ hψ
    let θ := ψ.comp (reciprocity (j ≫ f ≫ r) a)
    have ht : Continuous θ := hψ.comp (continuous_reciprocity _ _)
    have hσ {E : Type u} [Field E] [Finite E] (v : Spec (.of E) ⟶ S) :
        θ (fieldClass (j ≫ f ≫ r) (v ≫ s)) = 0 := by
      rw [show θ = ψ.comp (reciprocity (j ≫ f ≫ r) a) from rfl, AddMonoidHom.comp_apply,
        reciprocity_fieldClass, hz]
    intro E _ _ t
    rw [← reciprocity_fieldClass (j ≫ f ≫ r) a]
    exact hu θ ht (h χ hp hc) hσ (fun _ => hp _) t
  next he =>
    apply AddSubgroup.map_le_iff_le_comap.mpr
    exact hv ℓ hℓ he ψ hψ (fun _ => hp _) (hz w)

end HigherDimensionalClassFieldTheory.Wiesend
