/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Cycles.Zero.PositiveDegree
public import Nyll.ProCGroups.Abelian.PositiveDegreeQuotient

/-! # Finite cokernels of pushforwards of zero-cycles -/

public section

universe u

open CategoryTheory ProCGroups.Abelian

namespace AlgebraicGeometry.ChowZero

/-- Pushing a positive degree class forward shows that the norm subgroup has
finite index whenever the target has finite degree-zero Chow group. -/
theorem finite_quotient_push {k : Type u} [Field k] {Y X : Scheme.{u}} [Nonempty Y]
    (q : Y ⟶ Spec (.of k)) [IsProper q] (p : X ⟶ Spec (.of k)) [IsProper p]
    [Finite (degree p).ker] (f : Y ⟶ X) [IsProper f] (h : f ≫ p = q) :
    Finite (ChowZero p ⧸ (push q p f h).range) := by
  obtain ⟨b, hb⟩ := exists_positive_degree q
  apply finite_quotient_of_positive_degree (degree p) _ (push q p f h b)
  · rwa [degree_push]
  · exact ⟨b, rfl⟩

end AlgebraicGeometry.ChowZero
