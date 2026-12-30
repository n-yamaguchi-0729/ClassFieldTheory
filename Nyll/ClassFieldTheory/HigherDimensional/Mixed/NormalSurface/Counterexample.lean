/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.NormalSurface.Datum
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.AbelianDatum

/-! # Normality alone does not suffice in Lemma 3.1(ii)

On the complement of the vertex every point subgroup is the full group.
This holds on all normalized curves as well, but not at the vertex.
Consequently no open normal subgroup realizes the datum. -/

@[expose] public section

noncomputable section

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open Algebra.QuarticSurface

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed.NormalSurface

attribute [local instance] Algebra.QuarticSurface.isDomain

open CategoryTheory.PreGaloisCategory

attribute [local instance] finiteType normal

theorem abelian : datum.IsAbelian := by
  intro C
  apply abelian_quotient_iff.mpr
  intro a b
  rw [curve_eq_top]
  trivial

theorem dense_punctured : Dense (punctured : Set surface) := by
  intro v
  exact (genericPoint_specializes v).mem_closed isClosed_closure
    (subset_closure generic_mem_punctured)

theorem point_eq_top {E : Type} [Field E] [Finite E] (e : Spec (.of E) ⟶ surface)
    (he : Set.range e ⊆ punctured) : datum.points.point e = ⊤ := by
  apply (SplittingRule.Fits.top_iff (datum.points.fits_point e)
    (dense_fieldFrobeniusElements_smooth (𝟙 _) _)).mpr
  rw [rule_datum]
  intro F _ _ b hb
  exact ((he (Set.mem_range_self (b (genericPoint _)))) hb).elim

theorem point_origin_ne_top : datum.points.point origin ≠ ⊤ := by
  intro he
  have ht : (datum.points.rule.pull origin).Trivial :=
    (SplittingRule.Fits.top_iff (datum.points.fits_point origin)
    (dense_fieldFrobeniusElements_smooth (𝟙 _) _)).mp he
  rw [rule_datum] at ht
  exact not_split (by simpa only [SplittingRule.pull_splits, Category.id_comp] using ht (𝟙 _))

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (w : Spec (.of Ω) ⟶ surface)

/-- By density, every candidate is the full group. It would split at the vertex. -/
theorem not_effective : ¬test.Effective w := by
  rintro ⟨N, hn⟩
  have he : N = ⊤ := by
    apply eq_of_open_tests (p := base) punctured generic_mem_punctured
    intro E _ _ e g hu hg
    exact iff_of_true ((hn e hg).mpr fun hv =>
      ((hu (Set.mem_range_self (genericPoint _))) hv).elim) trivial
  exact not_split ((SplittingRule.Fits.top_iff hn
    (dense_fieldFrobeniusElements_normal base w)).mp he origin)

/-- **Counterexample to the normal version of 3.1(ii).** The subgroup
`⊤` induces all prescribed point subgroups on a dense open, but no
subgroup realizes the datum, even though it is bounded and abelian. -/
theorem counterexample :
    IsIntegral surface ∧ IsNormal surface ∧ ConnectedSpace surface ∧
    LocallyOfFiniteType base ∧ IsSeparated base ∧ QuasiCompact base ∧
    datum.IsBounded ∧ datum.IsAbelian ∧ Dense (punctured : Set surface) ∧
    (∀ {E : Type} [Field E] [Finite E] (e : Spec (.of E) ⟶ surface),
      Set.range e ⊆ punctured →
      ∀ s : fiber (Spec.algebraMap E (SeparableClosure E) ≫ e) ≅ fiber w,
      coverSubgroup ⊤ e (Spec.algebraMap E (SeparableClosure E)) s = datum.points.point e) ∧
    ¬∃ N : OpenNormalSubgroup π₁ᵉᵗ(w), datum.Realizes N := by
  refine ⟨inferInstance, normal, inferInstance, finiteType, inferInstance, inferInstance,
    bounded, abelian, dense_punctured, ?_, ?_⟩
  · intro E _ _ e he s
    rw [point_eq_top e he]
    exact le_antisymm (by intro a _; trivial) (by intro a _; trivial)
  · rintro ⟨N, hn⟩
    have h : datum.points.rule.Fits N := (datum.realizes_iff_fits N).mp hn
    rw [rule_datum] at h
    exact not_effective w ⟨N, h⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed.NormalSurface
