/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Localization.Free
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.TensorProduct.Finite

/-! # Principal neighbourhoods on which the section algebra is free -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped TensorProduct

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed


private theorem free_on_away_sections {D B E C : Type*} [CommRing D] [CommRing B]
    [CommRing E] [CommRing C] [Algebra D B] [Algebra D E] [Algebra D C]
    [Algebra B C] [Algebra E C] [IsScalarTower D B C] [IsScalarTower D E C]
    (r : D) [IsLocalization.Away r E] [IsLocalization.Away (algebraMap D B r) C]
    (hf : Module.Free (Localization.Away r) (LocalizedModule.Away r B)) :
    Module.Free E C := by
  let L := Localization.Away r
  have h := IsLocalization.Away.algebraMap_isUnit (S := E) r
  let : Algebra L E := (IsLocalization.Away.lift (S := L) r h).toAlgebra
  have : IsScalarTower D L E := IsScalarTower.of_algebraMap_eq'
    (IsLocalization.Away.lift_comp (S := L) r h).symm
  have : Module.Free L (L ⊗[D] B) :=
    Module.Free.of_equiv (LocalizedModule.equivTensorProduct (.powers r) B)
  have : Algebra.IsPushout D E B C := by
    rw [Algebra.IsPushout.comm, ← Algebra.isLocalization_iff_isPushout (.powers r) E,
      Algebra.algebraMapSubmonoid_powers]
    infer_instance
  exact Module.Free.of_equiv ((TensorProduct.AlgebraTensorModule.cancelBaseChange D L E E B).trans
    (Algebra.IsPushout.equiv D E B C).toLinearEquiv)

variable {X Y : Scheme.{u}} (q : Y ⟶ X) {W : X.Opens}

/-- Freeness of the ring of sections above an open relative to its base. -/
def FreeSections (W : X.Opens) : Prop :=
  letI := (q.app W).hom.toAlgebra
  Module.Free Γ(X, W) Γ(Y, q ⁻¹ᵁ W)

private theorem freeSections_basicOpen (hW : IsAffineOpen W)
    (hY : IsAffineOpen (q ⁻¹ᵁ W)) (r : Γ(X, W))
    (hf : letI := (q.app W).hom.toAlgebra
      Module.Free (Localization.Away r) (LocalizedModule.Away r Γ(Y, q ⁻¹ᵁ W))) :
    FreeSections q (X.basicOpen r) := by
  let i : X.basicOpen r ⟶ W := homOfLE (X.basicOpen_le r)
  let j := (Opens.map q.base).map i
  let := (q.app W).hom.toAlgebra
  let := (q.app (X.basicOpen r)).hom.toAlgebra
  let := (X.presheaf.map i.op).hom.toAlgebra
  let := (Y.presheaf.map j.op).hom.toAlgebra
  let := ((q.app W) ≫ Y.presheaf.map j.op).hom.toAlgebra
  have : IsScalarTower Γ(X, W) Γ(Y, q ⁻¹ᵁ W) Γ(Y, q ⁻¹ᵁ X.basicOpen r) :=
    IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower Γ(X, W) Γ(X, X.basicOpen r) Γ(Y, q ⁻¹ᵁ X.basicOpen r) :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom (q.naturality i.op).symm)
  have := hW.isLocalization_basicOpen r
  have := hY.isLocalization_of_eq_basicOpen (q.app W r) j (q.preimage_basicOpen r)
  exact free_on_away_sections r hf

/-- Locally at any point, a finite étale section algebra on an affine open
becomes finite free on a principal subopen. -/
theorem exists_basicOpen_freeSections (hW : IsAffineOpen W)
    (hY : IsAffineOpen (q ⁻¹ᵁ W)) (hfin : (q.app W).hom.Finite)
    (het : (q.app W).hom.Etale) (x : X) (hx : x ∈ W) :
    ∃ r : Γ(X, W), x ∈ X.basicOpen r ∧ FreeSections q (X.basicOpen r) := by
  let := (q.app W).hom.toAlgebra
  let B := Γ(Y, q ⁻¹ᵁ W)
  let D := Γ(X, W)
  have : Module.Finite D B := RingHom.finite_algebraMap.mp hfin
  have : Algebra.Etale D B := RingHom.etale_algebraMap.mp het
  have : Module.FinitePresentation D B :=
    Module.FinitePresentation.of_finite_of_finitePresentation D B
  let p := hW.primeIdealOf ⟨x, hx⟩
  have : Module.Free (Localization.AtPrime p.asIdeal)
      (LocalizedModule p.asIdeal.primeCompl B) :=
    Module.free_of_flat_of_isLocalRing
  obtain ⟨r, hr, hf, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl B)
    (Localization.AtPrime p.asIdeal)
  exact ⟨r, (hW.mem_basicOpen_iff_notMem_primeIdealOf ⟨x, hx⟩ r).mpr hr,
    freeSections_basicOpen q hW hY r hf⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
