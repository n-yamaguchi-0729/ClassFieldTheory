/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataVertical
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataHorizontal
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CoverTrivialization
public import Nyll.SchemeTheory.Morphisms.FiniteEtaleMultisection
import StacksFrontier.AlgebraicGeometry.Variety.Curve.RegularCompactification

/-! # Descent from a finite étale trivialization and reduction to extension from an open -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

local notation "ξ₀" F:max => Spec.algebraMap F (SeparableClosure F)

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable {p} {D : SplittingRule X} {Y T : Scheme.{u}}
    {L Ω : Type u} [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]

namespace IsCoveringDatum

variable [IsIntegral X] (h : IsCoveringDatum p D) (hX : IsRegular X)
    (z : Spec (.of Ω) ⟶ X)

include h in
/-- Dimension zero already occurs among the point tests. -/
theorem effective_of_dimension_zero (hd : topologicalKrullDim X ≤ 0) :
    D.Effective z := by
  have hc := Stacks.Topology.Dimension.isClosed_singleton_of_topologicalKrullDim_le_zero hd
    ((𝟙 X) (genericPoint X))
  let v : closedPoints X := ⟨_, hc⟩
  have := p.arithmetic_finite_residueField v
  obtain ⟨i, hi⟩ := Scheme.Hom.exists_factor_residue_of_closed_generic (𝟙 X) hc
  have he := SplittingRule.Effective.pull
    (h.points (F := X.residueField v.val) (X.fromSpecResidueField v.val)) i z
  rw [SplittingRule.pull_comp, show i ≫ X.fromSpecResidueField v.val = 𝟙 X from hi,
    SplittingRule.pull_id] at he
  exact he

include h hX in
/-- Finite quotient descent on an affine regular scheme. -/
theorem effective_of_killed [IsAffine X] (N : OpenNormalSubgroup π₁ᵉᵗ(z))
    (hn : D.KilledBy N) : ∃ M : OpenNormalSubgroup π₁ᵉᵗ(z), N ≤ M ∧ D.Fits M := by
  by_cases hc : IsClosed ({p (genericPoint X)} : Set (Spec (.of (ULift.{u} ℤ))))
  · by_cases hd : 0 < topologicalKrullDim X
    · obtain ⟨k, _, _, c, he⟩ := p.exists_vertical_structure hc
      let b := specULiftZIsTerminal.from (Spec (.of k))
      have : LocallyOfFiniteType (c ≫ b) := by rw [show c ≫ b = p from he]; infer_instance
      have : QuasiCompact (c ≫ b) := by rw [show c ≫ b = p from he]; infer_instance
      have : IsSeparated (c ≫ b) := by rw [show c ≫ b = p from he]; infer_instance
      have := locallyOfFiniteType_of_comp c b
      have := QuasiCompact.of_comp c b
      have := IsSeparated.of_comp c b
      have := smooth_of_isRegular_of_perfectField k c hX
      exact h.effective_of_killed_vertical c N hd hn
    · have := isNormal_of_isRegular X hX
      obtain ⟨M, hm⟩ := h.effective_of_dimension_zero z (le_of_not_gt hd)
      exact ⟨M, hm.le (dense_fieldFrobeniusElements_normal p z) hn, hm⟩
  have := dominant_of_nonclosed_integer_image p _ hc
  exact h.effective_of_killed_horizontal hn hX

include h hX in
/-- A connected finite étale trivializing cover suffices on an affine. -/
theorem effective_of_finite [IsAffine X] (W : FiniteEtale X) [ConnectedSpace W.left]
    (ht : (D.pull W.hom).Trivial) : D.Effective z := by
  obtain ⟨N, hl⟩ := exists_normal_subgroup_lifting z W
  have hn : D.KilledBy N := by
    intro F _ _ x g hg ha
    obtain ⟨y, rfl⟩ := hl x hg ha
    exact ht y
  obtain ⟨M, _, hm⟩ := h.effective_of_killed hX z N hn
  exact ⟨M, hm⟩

include h hX in
/-- Étale trivialization produces a realization on a nonempty affine open,
with no restrictions on the degree or monodromy of the cover. -/
theorem effective_on_open [IsIntegral Y] (i : Y ⟶ X) [Etale i] (ht : (D.pull i).Trivial) :
    ∃ U : X.Opens, (U : Set X).Nonempty ∧ IsAffineOpen U ∧ ∃ _ : IsIntegral U.toScheme,
      ∀ {F : Type u} [Field F] [IsSepClosed F] (w : Spec (.of F) ⟶ U.toScheme),
        (D.pull U.ι).Effective w := by
  have := p.arithmetic_noetherian
  obtain ⟨U, hu, ha, Z, d, j, _, _, _, _, _, hj⟩ := exists_affine_open_finiteEtale i
  have : Nonempty U.toScheme := hu.to_subtype
  have : IsAffine U.toScheme := ha
  have := isIntegral_of_isOpenImmersion U.ι
  refine ⟨U, hu, ha, inferInstance, ?_⟩
  intro F _ _ w
  have : IsFiniteEtale d := ⟨⟩
  have : ConnectedSpace (FiniteEtale.mk d).left := inferInstanceAs (ConnectedSpace Z)
  apply (h.pull (U.ι ≫ p) U.ι).effective_of_finite (hX.restrict U) w (FiniteEtale.mk d)
  intro K _ _ x
  let x' : Spec (.of K) ⟶ Z := x
  change D.splits ((x' ≫ d) ≫ U.ι)
  rw [Category.assoc, ← hj, ← Category.assoc]
  exact ht (x' ≫ j)

end IsCoveringDatum

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
