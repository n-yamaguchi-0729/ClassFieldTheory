/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointExtension
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianBasePoint
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Galois.AbsoluteNormCoordinates
public import Nyll.GaloisCohomology.Topology.SeparableGaloisMap

/-! # Functoriality of geometric points for absolute Galois restriction -/

public section

universe u

open CategoryTheory ProCGroups.Abelian FunctionField LocalClassFieldTheory
open Field.absoluteGaloisGroup

namespace AlgebraicGeometry.FiniteEtale

variable {K L : Type u} [Field K] [Field L]
    {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    (f : Y ⟶ X) (j : Spec (.of K) ⟶ X) (i : Spec (.of L) ⟶ Y)
    (r : K →+* L) (h : Spec.map (CommRingCat.ofHom r) ≫ j = i ≫ f)

local notation "E" => SeparableClosure K
local notation "F" => SeparableClosure L
local notation "x" => (ξ K E ≫ j)
local notation "y" => (ξ L F ≫ i)
local notation "u" => Spec.map (CommRingCat.ofHom (separableClosureLift r))

include h in
omit [IsIntegral X] [IsIntegral Y] in
theorem separableSource_square : u ≫ x = y ≫ f := by
  have hξ : u ≫ ξ K E = ξ L F ≫ Spec.map (CommRingCat.ofHom r) := by
    change u ≫ Spec.map (CommRingCat.ofHom (algebraMap K E)) =
      Spec.map (CommRingCat.ofHom (algebraMap L F)) ≫ Spec.map (CommRingCat.ofHom r)
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun a : K →+* F => Spec.map (CommRingCat.ofHom a))
      (RingHom.ext (separableClosureLift_algebraMap r))
  rw [← Category.assoc, hξ, Category.assoc, h, Category.assoc]

include h in
omit [IsIntegral Y] in
/-- The actual map of fibre functors intertwines Galois restriction
even in the presence of a purely inseparable field extension. -/
theorem separableSource_conj (σ : Gal(F/L)) :
    (extendFiberIso x (y ≫ f) u (separableSource_square f j i r h)).symm.conjAut
      (fundamentalGroupHom f y (fieldSourceAbsoluteGaloisHom L F i σ)) =
        fieldSourceAbsoluteGaloisHom K E j (separableMap r σ) := by
  let τ := separableMap r σ
  have hL := fundamentalGroupHom_point_of_point_action
    i (ξ L F) (suppliedGaloisEquivFundamentalGroup L F σ)
    σ.toRingHom (suppliedGaloisEquivFundamentalGroup_point L F σ)
  have hf := fundamentalGroupHom_point_of_point_action
    f y (fieldSourceAbsoluteGaloisHom L F i σ) σ.toRingHom hL
  have hK := fundamentalGroupHom_point_of_point_action
    j (ξ K E) (suppliedGaloisEquivFundamentalGroup K E τ)
    τ.toRingHom (suppliedGaloisEquivFundamentalGroup_point K E τ)
  refine conjAut_extendFiberIso _ _ _ _ _ _ _ _ hK hf ?_
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun a : E →+* F => Spec.map (CommRingCat.ofHom a))
    (RingHom.ext (separableMap_commutes r σ))

include h in
omit [IsIntegral Y] in
/-- The induced square of topological abelianizations with the native
map used by global Artin reciprocity. -/
theorem nativeSourceAbelianMap_naturality (a : localAbsoluteAbelianProfinite L) :
    abelianFundamentalGroupHom y f x
      (TopologicalAbelianization.map (fieldSourceAbsoluteGaloisHom L F i) a) =
      TopologicalAbelianization.map (fieldSourceAbsoluteGaloisHom K E j)
        (nativeAbsoluteAbelianMap r a) := by
  obtain ⟨σ, rfl⟩ := TopologicalAbelianization.surjective_mk _ a
  rw [TopologicalAbelianization.map_apply_mk, abelianFundamentalGroupHom_mk _ _ _
    (extendFiberIso x (y ≫ f) u (separableSource_square f j i r h)).symm,
    separableSource_conj f j i r h σ]
  exact (TopologicalAbelianization.map_apply_mk _ _).symm

end AlgebraicGeometry.FiniteEtale
