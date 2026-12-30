/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceExternalApproximation
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePrimeVanishing

/-! # Generic boundary conditions on curves through a point

A rational function satisfying the boundary conditions only along curves
through a given point can be multiplied by a principal unit at that point
so as to satisfy the conditions along every boundary curve.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor

variable {X : Scheme.{u}} [IsIntegral X] (I : X.IdealSheafData) (x : X)

/-- The principal condition at the generic points of boundary curves through `x`. -/
def IncidentPrincipal (u : X.functionFieldˣ) : Prop :=
  ∀ η ∈ boundaryGenerics I, η ⤳ x → u ∈ principalAt I η

/-- The unit condition at the generic points of boundary curves through `x`. -/
def IncidentRegular (v : X.functionFieldˣ) : Prop :=
  ∀ η ∈ boundaryGenerics I, η ⤳ x → v ∈ regularUnits η

theorem GenericallyRegular.incident {v : X.functionFieldˣ} (hv : GenericallyRegular I v) :
    IncidentRegular I x v := fun _ h _ => hv _ h.1 h.2

theorem GenericallyPrincipal.incident {u : X.functionFieldˣ} (hu : GenericallyPrincipal I u) :
    IncidentPrincipal I x u := fun _ h _ => hu _ h.1 h.2

variable [JacobsonSpace X] (hd : ∀ z : Boundary I, coheight z.val.val = 2)
    (hi : genericPoint X ∉ I.support)

include hd hi in
theorem coheight_boundary_generic {η : X} (h : η ∈ boundaryGenerics I) :
    coheight η = 1 := by
  obtain ⟨y, hy, hc⟩ := nonempty_inter_closedPoints
    (show (closure ({η} : Set X)).Nonempty from ⟨η, subset_closure rfl⟩)
    isClosed_closure.isLocallyClosed
  have he := specializes_iff_mem_closure.mpr hy
  have hy' := he.mem_closed I.support.isClosed h.1
  have hyη : η ∈ awayPoint y := (mem_awayPoint _ _).mpr (fun e =>
    h.2 ((he.antisymm e).eq.symm ▸ hc))
  exact Puncture.coheight_of_strict (hd ⟨⟨y, hc⟩, hy'⟩) he hyη (fun e => hi (e ▸ h.1))

variable [IsNoetherian X] [IsNormal X] (hX : HasCommonAffine X)
    (hf : (boundaryGenerics I).Finite) (z : Boundary I)

include hd hi hX hf in
theorem exists_boundary_correction (u : X.functionFieldˣ) :
    ∃ l ∈ principalAt I z.val.val, ∀ η ∈ boundaryGenerics I, ¬ η ⤳ z.val.val →
      u * l ∈ principalAt I η := by
  let s := {η ∈ boundaryGenerics I | ¬ η ⤳ z.val.val}
  have hv (η : X) (h : η ∈ s) : IsDiscreteValuationRing (X.presheaf.stalk η) :=
    isDiscreteValuationRing_stalk_of_coheight_eq_one (coheight_boundary_generic I hd hi h.1)
  obtain ⟨l, hl, he⟩ := exists_external_principal z.val.val I s (hf.subset fun _ h => h.1)
    (fun _ h => h.2) hv hi z.property (fun _ h => h.1.1) hX u
  exact ⟨l, hl, fun η h hn => he η ⟨h, hn⟩⟩

include hd hi hX hf in
theorem exists_genericallyPrincipal {u : X.functionFieldˣ} (hu : IncidentPrincipal I z.val.val u) :
    ∃ l ∈ principalAt I z.val.val, GenericallyPrincipal I (u * l) := by
  obtain ⟨l, hl, he⟩ := exists_boundary_correction I hd hi hX hf z u
  refine ⟨l, hl, fun η h hn => ?_⟩
  by_cases e : η ⤳ z.val.val
  · exact Subgroup.mul_mem _ (hu _ ⟨h, hn⟩ e) (e.mem_open (isOpen_principalAt I l) hl)
  · exact he η ⟨h, hn⟩ e

include hd hi hX hf in
theorem exists_genericallyRegular {v : X.functionFieldˣ} (hv : IncidentRegular I z.val.val v) :
    ∃ l ∈ principalAt I z.val.val, GenericallyRegular I (v * l) := by
  obtain ⟨l, hl, he⟩ := exists_boundary_correction I hd hi hX hf z v
  refine ⟨l, hl, fun η h hn => ?_⟩
  by_cases e : η ⤳ z.val.val
  · exact Subgroup.mul_mem _ (hv _ ⟨h, hn⟩ e)
      (DVR.principal_mono _ le_top (e.mem_open (isOpen_principalAt I l) hl))
  · exact DVR.principal_mono _ le_top (he η ⟨h, hn⟩ e)

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
