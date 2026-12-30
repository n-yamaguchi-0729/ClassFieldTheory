/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.LocalGeometry.PuncturedDVR
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.Topology.AlexandrovDiscrete
import StacksFrontier.AlgebraicGeometry.Descent.Germs.EtaleQuasiFinite

/-! # Open local spectra in étale neighbourhoods of a discrete valuation ring

An affine étale scheme over a DVR has finitely many points. The smallest
open containing a given point is consequently affine and local.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace

theorem finite_spec_dvr (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] :
    Finite (Spec (.of R)) := by
  let F := FractionRing R
  let i := Spec.map (CommRingCat.ofHom (algebraMap R F))
  have h : (Set.range i).Finite := Set.finite_range i
  apply Set.finite_univ_iff.mp
  apply (h.insert (closedPoint R)).subset
  intro x _
  by_cases hx : x = closedPoint R
  · exact .inl hx
  · right
    rw [show Set.range i = _ from range_SpecMap_fractionField_of_dvr R F]
    exact hx

private theorem isLocal_of_specializes (S : Type u) [CommRing S] (y : Spec (.of S))
    (hy : ∀ x : Spec (.of S), x ⤳ y) : IsLocalRing S := by
  let q : PrimeSpectrum S := y
  have hm : ∀ m : Ideal S, m.IsMaximal → m = q.asIdeal := by
    intro m h
    let p : PrimeSpectrum S := ⟨m, h.isPrime⟩
    exact h.eq_of_le q.isPrime.ne_top ((PrimeSpectrum.le_iff_specializes p q).mpr (hy p))
  obtain ⟨m, h, _⟩ := Ideal.exists_le_maximal q.asIdeal q.isPrime.ne_top
  exact IsLocalRing.of_unique_max_ideal ⟨m, h, fun l hl => (hm l hl).trans (hm m h).symm⟩

/-- A point in a finite scheme has a local affine open neighbourhood. -/
theorem exists_local_open_of_finite {Y : Scheme.{u}} [Finite Y] (y : Y) :
    ∃ (S : CommRingCat.{u}) (_ : IsLocalRing S) (j : Spec S ⟶ Y),
      IsOpenImmersion j ∧ y ∈ Set.range j := by
  let D : Y.Opens := ⟨{z | z ⤳ y}, isOpen_iff_forall_specializes.mpr
    (fun _ _ h h' => h.trans h')⟩
  obtain ⟨V, hV, hy, h⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ D from specializes_refl _)
  have hr : y ∈ Set.range hV.fromSpec := by rwa [hV.range_fromSpec]
  refine ⟨Γ(Y, V), ?_, hV.fromSpec, inferInstance, hr⟩
  obtain ⟨z, hz⟩ := hr
  apply isLocal_of_specializes Γ(Y, V) z
  intro w
  apply hV.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp
  rw [hz]
  apply h
  change hV.fromSpec w ∈ (V : Set Y)
  rw [← hV.range_fromSpec]
  exact ⟨w, rfl⟩

/-- Shrink an arbitrary étale neighbourhood over the DVR to a local affine one. -/
theorem exists_local_open {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {Y : Scheme.{u}} (p : Y ⟶ Spec (.of R)) [Etale p] (y : Y) :
    ∃ (S : CommRingCat.{u}) (_ : IsLocalRing S) (j : Spec S ⟶ Y),
      IsOpenImmersion j ∧ y ∈ Set.range j := by
  obtain ⟨V, hV, hy, _⟩ := exists_isAffineOpen_mem_and_subset
    (show y ∈ (⊤ : Y.Opens) from trivial)
  let f := hV.fromSpec ≫ p
  have := finite_spec_dvr R
  have : LocallyQuasiFinite f := (locallyQuasiFinite_of_etale f).2
  have : Finite (Spec Γ(Y, V)) := Set.finite_univ_iff.mp (f.finite_preimage (Set.finite_univ))
  obtain ⟨z, hz⟩ := (show y ∈ Set.range hV.fromSpec by rwa [hV.range_fromSpec])
  obtain ⟨S, _, j, _, w, hw⟩ := exists_local_open_of_finite z
  exact ⟨S, inferInstance, j ≫ hV.fromSpec, inferInstance, w,
    (congrArg hV.fromSpec hw).trans hz⟩

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
