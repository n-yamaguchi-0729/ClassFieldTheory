/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.PunctureChart
public import Nyll.SchemeTheory.Nisnevich.PunctureGerm

/-! # Pullback of punctured germs to distinguished étale charts

The unique lift condition identifies the inverse image of the
puncture. The resulting map on cohomology of germs may be computed
on any subordinate open of the chart. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {x : X} {U V W A B : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

open MilnorSupport

variable {P : X.Etale} {D E L : P.left.Opens} {y : P.left}
    {G : Sheaf P.left.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    (t : (restrictSheaf P).obj F ≅ G)

open OrderDual

variable (c : PointExcision (schemeMap P) x y)

include c in
theorem chart_mem (h : x ∈ U) : y ∈ P.hom ⁻¹ᵁ U :=
  show schemeMap P y ∈ U from c.over ▸ h

include c in
theorem chart_puncture (i : D ≤ P.hom ⁻¹ᵁ U) :
    D ⊓ awayPoint y ≤ P.hom ⁻¹ᵁ (U ⊓ awayPoint x) := by
  intro z hz
  exact ⟨i hz.1, show z ∈ (schemeMap P) ⁻¹ᵁ awayPoint x from c.preimage.symm ▸ hz.2⟩

/-- Pull one representative on the base to the punctured germ of the chart. -/
def germPullAt (h : x ∈ U) (n : ℕ) : OpenH F (U ⊓ awayPoint x) n →+ Germ G y n :=
  (germ G y (chart_mem c h) n).comp (chartPull t (chart_puncture c le_rfl) n)

theorem germPullAt_res (h : x ∈ U) (i : U ≤ V) (a : OpenH F (V ⊓ awayPoint x) n) :
    germPullAt t c h n (openRes F (inf_le_inf_right _ i) n a) =
      germPullAt t c (i h) n a := by
  have k : P.hom ⁻¹ᵁ U ≤ P.hom ⁻¹ᵁ V := fun _ hz => i hz
  have j : (P.hom ⁻¹ᵁ V) ⊓ awayPoint y ≤ P.hom ⁻¹ᵁ (V ⊓ awayPoint x) :=
    chart_puncture c le_rfl
  exact (congrArg (germ G y (chart_mem c h) n)
    (chartPull_res t (chart_puncture c le_rfl) j (inf_le_inf_right _ k)
      (inf_le_inf_right (awayPoint x) i) a)).trans
    (germ_res (chart_mem c h) k (chartPull t j n a))

/-- Pullback between the direct limits over punctured neighbourhoods. -/
def germPull (n : ℕ) : Germ F x n →+ Germ G y n := by
  classical
  exact AddCommGroup.DirectLimit.lift (stage F x n) (stageMap F x n) (Germ G y n)
    (fun U => germPullAt t c (ofDual U).mem n)
    (fun _ U i a => germPullAt_res t c (ofDual U).mem i a)

theorem germPull_germ (h : x ∈ U) (a : OpenH F (U ⊓ awayPoint x) n) :
    germPull t c n (germ F x h n a) = germPullAt t c h n a := by
  classical
  exact AddCommGroup.DirectLimit.lift_of (G := stage F x n) (f := stageMap F x n)
    (Germ G y n) (fun V => germPullAt t c (ofDual V).mem n) _
    (toDual (⟨U, h⟩ : OpenNhdsOf x)) a

theorem germPull_germ_of_le (h : x ∈ U) (k : y ∈ D) (i : D ≤ P.hom ⁻¹ᵁ U)
    (a : OpenH F (U ⊓ awayPoint x) n) :
    germPull t c n (germ F x h n a) =
      germ G y k n (chartPull t (chart_puncture c i) n a) := by
  rw [germPull_germ, germPullAt, AddMonoidHom.comp_apply,
    chartPull_restrict t (chart_puncture c i) (chart_puncture c le_rfl)
      (inf_le_inf_right (awayPoint y) i), germ_res k i]

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
