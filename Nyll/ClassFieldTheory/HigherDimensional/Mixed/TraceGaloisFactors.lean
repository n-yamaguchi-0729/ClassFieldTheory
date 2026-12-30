/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TraceChartFactors
public import Nyll.EtaleFundamentalGroups.GaloisCovers.AffineComponentFields

/-! # The splitting of a trace chart along a curve

The coordinate algebra of the whole pullback may be disconnected. The
monomorphism for one connected component and Galois transitivity identify
all its field factors over the generic point of the curve.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

variable {X T : Scheme.{u}} {U : X.Opens} [ConnectedSpace U.toScheme]
    {K L : Type u} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    [Algebra.IsSeparable K L] (W : FiniteEtale U.toScheme) [IsGalois W]

local notation "iKL" => Spec.map (CommRingCat.ofHom (algebraMap K L))

/-- The field of any component gives the required trace factors on
every admissible chart containing the given point. -/
theorem traceChartFactors_of_component (b : Spec (.of K) ⟶ U.toScheme)
    (a : Spec (.of L) ⟶ W.left) (h : a ≫ W.hom = iKL ≫ b)
    [Mono (Limits.pullback.lift a iKL h)] :
    TraceChartFactors W.hom b L := by
  intro V f hf base hc ring
  obtain ⟨hB, hfin, het⟩ := finiteEtale_sections_of_le W.hom (hf.affine.basicOpen f) hf.le
  have : Module.Finite Γ(X, X.basicOpen f) (traceSectionRing W.hom f) :=
    RingHom.finite_algebraMap.mp hfin
  have : Algebra.Etale Γ(X, X.basicOpen f) (traceSectionRing W.hom f) :=
    RingHom.etale_algebraMap.mp het
  apply exists_pi_of_galois_component W b a h U.ι (hf.affine.basicOpen f).fromSpec
    hB.fromSpec _ hc
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback
  · change hB.fromSpec ≫ W.hom ≫ U.ι =
      Spec.map ((W.hom ≫ U.ι).app (X.basicOpen f)) ≫ (hf.affine.basicOpen f).fromSpec
    rw [Scheme.Hom.app_eq_appLE]
    exact ((hf.affine.basicOpen f).SpecMap_appLE_fromSpec (W.hom ≫ U.ι) hB le_rfl).symm
  · rw [IsAffineOpen.opensRange_fromSpec, IsAffineOpen.opensRange_fromSpec]

/-- The generic field of a connected component after restriction to a
normalized curve can be used on every chart simultaneously. -/
theorem traceChartFactors_of_curve (x : T ⟶ U.toScheme) (V : FiniteEtale T)
    (j : V.left ⟶ W.left) (h : j ≫ W.hom = V.hom ≫ x)
    [Mono (Limits.pullback.lift j V.hom h)] (b : Spec (.of K) ⟶ T)
    (a : Spec (.of L) ⟶ V.left) (ha : a ≫ V.hom = iKL ≫ b)
    [Mono (Limits.pullback.lift a iKL ha)] :
    TraceChartFactors W.hom (b ≫ x) L := by
  have he : (a ≫ j) ≫ W.hom = iKL ≫ b ≫ x := by
    rw [Category.assoc, h, ← Category.assoc, ha, Category.assoc]
  have := mono_component_field_lift x V.hom W.hom j h b a ha he
  intro R t ht base hc
  exact traceChartFactors_of_component W (b ≫ x) (a ≫ j) he t ht hc

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
