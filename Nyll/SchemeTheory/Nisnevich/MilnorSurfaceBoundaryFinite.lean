/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceBoundary
public import Nyll.SchemeTheory.Nisnevich.MilnorSupportClosedGerm

/-! # Finiteness and nontriviality of the local modulus conditions -/

@[expose] public section

noncomputable section

universe u

open TopologicalSpace

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

variable {X : Scheme.{u}} [IsIntegral X] (hd : Order.height (genericPoint X) = 1)
    (I : X.IdealSheafData) (hi : genericPoint X ∉ I.support)

include hd hi in
/-- The support of a generically trivial modulus on a Noetherian integral
curve is a finite family of closed points. -/
theorem boundary_finite [NoetherianSpace X] : Finite (Boundary I) := by
  obtain ⟨S, hS⟩ := exists_punctured I.support.compl (by
    intro x hx
    exact isClosed_of_strict_specialization hd.le (genericPoint_specializes x)
      (fun he => hx (he ▸ hi)))
  have h (x : Boundary I) : x.val ∈ S := by
    by_contra hn
    have he := (closedPoint_mem_punctured S x.val).mpr hn
    rw [hS] at he
    exact he x.property
  exact Finite.of_injective (fun x : Boundary I => (⟨x.val, h x⟩ : S))
    (fun _ _ he => Subtype.ext (congrArg (fun p : S => p.val) he))

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
