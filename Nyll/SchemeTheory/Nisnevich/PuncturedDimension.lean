/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.HenselianPoint
public import Nyll.SchemeTheory.LocalGeometry.PuncturedSpectrum
import StacksFrontier.AlgebraicGeometry.Chow.RationalFunctions.Etale

/-! # Dimension of an open containing no closed points of the ambient scheme -/

@[expose] public section

noncomputable section

universe u

open TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

variable {X : Scheme.{u}} {n : ℕ}

/-- Removing all closed points lowers the upper bound on dimension by one. -/
theorem dim_le_of_no_closedPoints (U : X.Opens)
    (hd : topologicalKrullDim X ≤ ((n + 1 : ℕ) : WithBot ℕ∞))
    (hu : ∀ x ∈ U, ¬ IsClosed ({x} : Set X)) :
    topologicalKrullDim U.toScheme ≤ n := by
  rw [topologicalKrullDim,
    krullDim_eq_of_orderIso (irreducibleSetEquivPoints (α := U.toScheme)),
    krullDim_eq_iSup_coheight]
  refine iSup_le fun x => ?_
  have hc : coheight x < ((n + 1 : ℕ) : ℕ∞) := by
    apply lt_of_not_ge
    intro h
    exact hu (U.ι x) x.property (isClosed_of_top_codimension hd (by
      rw [coheight_eq_of_etale U.ι x]
      exact h))
  rw [Nat.cast_add, Nat.cast_one, ENat.lt_add_one_iff (ENat.natCast_ne_top n)] at hc
  exact_mod_cast hc

variable (R : Type u) [CommRing R] [IsLocalRing R]

theorem punctured_singleton_local :
    punctured {closedPointOfLocal R} = puncturedSpectrumOpen R := by
  apply SetLike.ext
  intro x
  rw [mem_punctured]
  simp only [Finset.mem_singleton, forall_eq]
  exact ne_comm.trans (mem_puncturedSpectrumOpen_iff R x).symm

theorem topologicalKrullDim_punctured
    (hd : ringKrullDim R ≤ ((n + 1 : ℕ) : WithBot ℕ∞)) :
    topologicalKrullDim (puncturedSpectrum R) ≤ n := by
  have h : topologicalKrullDim (Spec (.of R)) ≤ ((n + 1 : ℕ) : WithBot ℕ∞) :=
    (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim R).le.trans hd
  apply dim_le_of_no_closedPoints (puncturedSpectrumOpen R) h
  intro x hx hc
  exact (mem_puncturedSpectrumOpen_iff R x).mp hx (Set.mem_singleton_iff.mp
    (hc.closure_subset (IsLocalRing.specializes_closedPoint x).mem_closure)).symm

end AlgebraicGeometry.Scheme.Nisnevich
