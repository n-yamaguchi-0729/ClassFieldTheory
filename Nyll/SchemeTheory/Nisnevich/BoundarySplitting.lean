/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.ConiveauBoundary

/-! # Splitting a relation along a disjoint point closure -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    {S T R : Finset (closedPoints X)} {x : closedPoints X} {n : ℕ} {A B : X.Opens}

theorem openRes_zero_after_puncturing (h : S ⊆ T) (he : punctured T ⊓ B ≤ A)
    (a : OpenH F (punctured S) n)
    (ha : openRes F (inf_le_left : punctured S ⊓ A ≤ punctured S) n a = 0) :
    openRes F (inf_le_left : punctured T ⊓ B ≤ punctured T) n
      (openRes F (punctured_antitone h) n a) = 0 := by
  rw [openRes_comp]
  exact openRes_zero_of_le _ _ (le_inf (inf_le_left.trans (punctured_antitone h)) he) a ha

variable [NoetherianSpace X]

/-- If the support in a punctured scheme is the disjoint union of a
point closure and a residual support, only the residual support remains
to be handled in order to write the relation as a coniveau boundary. -/
theorem finiteBoundary_mem_of_disjoint (p : PointOne X)
    (h : punctured S ≤ awayPoint p.val ⊔ A) (a : OpenH F (punctured S) n)
    (ha : openRes F (inf_le_left : punctured S ⊓ (awayPoint p.val ⊓ A) ≤ punctured S) n a = 0)
    (ih : ∀ b : OpenH F (punctured S) n,
      openRes F (inf_le_left : punctured S ⊓ A ≤ punctured S) n b = 0 →
        finiteBoundary F S n b ∈ (coniveauBoundary F n).range) :
    finiteBoundary F S n a ∈ (coniveauBoundary F n).range := by
  let U := punctured S
  let V := U ⊓ awayPoint p.val
  let W := U ⊓ A
  have hV : V ≤ U := inf_le_left
  have hW : W ≤ U := inf_le_left
  have hw : U ≤ V ⊔ W := by
    intro z hz
    exact (h hz).imp (fun h' => ⟨hz, h'⟩) (fun h' => ⟨hz, h'⟩)
  have hr : V ⊓ W ≤ U ⊓ (awayPoint p.val ⊓ A) :=
    fun _ hz => ⟨hz.1.1, hz.1.2, hz.2.2⟩
  obtain ⟨b, c, he⟩ := openH_eq_add_of_disjoint hV hW hw a
    (openRes_zero_of_le _ _ hr a ha)
  rw [← he, map_add]
  exact (coniveauBoundary F n).range.add_mem
    (finiteBoundary_mem_range_of_closure (S := S) p b)
    (ih _ ((openRes_eq_zero_iff hW _).mpr ⟨c, rfl⟩))

end AlgebraicGeometry.Scheme.Nisnevich
