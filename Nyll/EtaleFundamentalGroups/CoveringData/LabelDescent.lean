/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.CoveringData.Labelled

/-! # Recovering the labels of effective covering data

The argument of Kerz–Schmidt 8.6 works with an arbitrary discrete abelian
target. An inert curve selects one labelling of the finite global quotient.
The difference has larger kernels on all curves, so its realization must be
trivial. This also keeps any imposed ramification bound.
-/

public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian
open ProCGroups.ProC.OpenNormalSubgroup

namespace AlgebraicGeometry.FiniteEtale.CoveringDatum.Characters

variable {k E L Ω : Type u} [Field k] [Finite k] [Field E] [Finite E]
    [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]
    {X Y : Scheme.{u}} [IsIntegral X] {p : X ⟶ Spec (.of k)}
    {T : Type v} [CommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (χ : Characters p T) {z : Spec (.of Ω) ⟶ X}
    {N : OpenNormalSubgroup π₁ᵉᵗ(z)} (h : χ.datum.Realizes N)

local notation "B" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "Ab" => TopologicalAbelianization.mk

include h in
omit [Finite k] in
theorem mem_iff_value {x : Spec (.of E) ⟶ X} {a : π₁ᵉᵗ(z)}
    (ha : IsFieldFrobenius z x a) : a ∈ N ↔ χ.value x = 1 :=
  ha.mem_iff_splitsAt N (h.1 x)

/-- Realizability of the kernels of compatible labels, also after
passing to quotients on the individual curves. -/
@[expose] def EffectiveQuotients (z : Spec (.of Ω) ⟶ X) : Prop :=
  ∀ η : Characters p T,
    (∀ {C : Scheme.{u}} [IsIntegral C] (j : C ⟶ X) [IsFinite j]
      [SmoothOfRelativeDimension 1 (j ≫ p)] {F : Type u} [Field F] [IsSepClosed F]
      (v : Spec (.of F) ⟶ C), χ.datum.curve j v ≤ η.datum.curve j v) →
    ∃ M : OpenNormalSubgroup π₁ᵉᵗ(z), η.datum.Realizes M

variable [IsIntegral Y] (i : Y ⟶ X) [IsFinite i] [SmoothOfRelativeDimension 1 (i ≫ p)]
    (w : Spec (.of L) ⟶ Y) (s : fiber (w ≫ i) ≅ fiber z)
    (hs : Function.Surjective (pullbackQuotient (quotientProj N) i w s))

include h hs in
omit [Finite k] in
private theorem candidate :
    ∃ ψ : B →ₜ* T, (∀ a, a ∈ N → ψ (Ab _ a) = 1) ∧
      ∀ g, ψ (Ab _ (s.conjAut (fundamentalGroupHom i w g))) = χ.curve i w g := by
  let ρ := pullbackQuotient (quotientProj N) i w s
  let f := (χ.curve i w).toMonoidHom
  have he : f.ker = ρ.toMonoidHom.ker := by
    change (χ.datum.curve i w).toSubgroup = _
    rw [← h.2 i w s]
    ext g
    exact (QuotientGroup.eq_one_iff (N := N.toSubgroup)
      (s.conjAut (fundamentalGroupHom i w g))).symm
  let e := QuotientGroup.liftEquiv f.ker (φ := ρ.toMonoidHom) hs he
  let u : (π₁ᵉᵗ(z) ⧸ N.toSubgroup) →ₜ* T :=
    ⟨(QuotientGroup.kerLift f).comp e.symm.toMonoidHom, continuous_of_discreteTopology⟩
  refine ⟨TopologicalAbelianization.lift (u.comp (quotientProj N)), ?_, ?_⟩
  · intro a ha
    change u (quotientProj N a) = 1
    rw [show quotientProj N a = 1 from (QuotientGroup.eq_one_iff a).mpr ha, map_one]
  · intro g
    change QuotientGroup.kerLift f (e.symm (e (QuotientGroup.mk' f.ker g))) = f g
    rw [e.symm_apply_apply]
    rfl

include h hs in
omit [Finite k] in
/-- A single inert curve suffices to recover the actual character, even
if the common target has infinitely many elements. -/
theorem exists_of_inert (hd : Dense (fieldFrobeniusElements z))
    (heff : χ.EffectiveQuotients z) : ∃ ψ : B →ₜ* T, χ.Realizes ψ := by
  obtain ⟨ψ, hk, he⟩ := χ.candidate h i w s hs
  let η := χ.difference ψ
  have hle : ∀ {C : Scheme.{u}} [IsIntegral C] (j : C ⟶ X) [IsFinite j]
      [SmoothOfRelativeDimension 1 (j ≫ p)] {F : Type u} [Field F] [IsSepClosed F]
      (v : Spec (.of F) ⟶ C), χ.datum.curve j v ≤ η.datum.curve j v := by
    intro C _ j _ _ F _ _ v g hg
    let t := (nonempty_fiber_iso (v ≫ j) z).some
    have hu : t.conjAut (fundamentalGroupHom j v g) ∈ N := by
      change g ∈ coverSubgroup N j v t
      rwa [h.2 j v t]
    change χ.curve j v g / ψ (abelianFundamentalGroupHom v j z (Ab _ g)) = 1
    rw [abelianFundamentalGroupHom_mk _ _ _ t, hk _ hu, div_one]
    exact hg
  obtain ⟨M, hm⟩ := heff η hle
  have hn : N ≤ M := by
    apply openNormal_le_of_frobenius hd
    rintro a ⟨F, _, _, x, ha⟩ haN
    apply (η.mem_iff_value hm ha).mpr
    rw [show η = χ.difference ψ from rfl, difference_value, (χ.mem_iff_value h ha).mp haN,
      ← ha.abelian, hk _ haN, div_one]
  have hall (g : π₁ᵉᵗ(z)) : g ∈ M := by
    obtain ⟨a, ha⟩ := hs (quotientProj N g)
    let b := s.conjAut (fundamentalGroupHom i w a)
    have hb : b ∈ M := by
      change a ∈ coverSubgroup M i w s
      rw [hm.2 i w s]
      change χ.curve i w a / ψ (abelianFundamentalGroupHom w i z (Ab _ a)) = 1
      rw [abelianFundamentalGroupHom_mk _ _ _ s, he, div_eq_one]
    have hbg : b⁻¹ * g ∈ N := QuotientGroup.eq.mp ha
    exact (M.toSubgroup.mul_mem_cancel_left (M.toSubgroup.inv_mem hb)).mp (hn hbg)
  refine ⟨ψ, ?_⟩
  intro F _ _ x
  obtain ⟨g, hg⟩ := exists_fieldFrobenius z x
  have hv := (η.mem_iff_value hm hg).mp (hall g)
  rw [show η = χ.difference ψ from rfl, difference_value, div_eq_one] at hv
  exact hv.symm

end AlgebraicGeometry.FiniteEtale.CoveringDatum.Characters
