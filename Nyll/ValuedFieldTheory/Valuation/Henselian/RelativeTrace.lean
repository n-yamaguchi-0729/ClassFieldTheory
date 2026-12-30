/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.RingTheory.Trace.Basic
public import Nyll.ValuedFieldTheory.Valuation.Henselian.AlgebraicExtensionUniqueness
public import Nyll.ValuedFieldTheory.Valuation.Henselian.RelativeSeparableClosure
import Nyll.ValuedFieldTheory.Valuation.UniqueRing

/-! # Relative separable closedness of a dense Henselian subfield

For a finite separable subextension inside a valued field, a trace-one
element gives a linear retraction to the dense ground field. Henselianity
makes the trace contractive by integrality. The retraction must therefore
be the identity. This works for valuations of arbitrary rank and needs
no completeness of the ambient field. -/

public section

namespace ValuationTheory.Henselian

open IntermediateField
open scoped IntermediateField

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] [Valued L Γ]

private theorem isOpen_lt_value (x : L) :
    IsOpen {y : L | Valued.v y < Valued.v x} := by
  simpa only [Valuation.restrict_lt_iff] using Valued.isOpen_ball L (Valued.v.restrict x)

/-- A dense field embedding preserves the actual set of valuation values. -/
theorem range_valuation_comap_of_denseRange (hd : DenseRange (algebraMap K L)) :
    Set.range ((Valued.v : Valuation L Γ).comap (algebraMap K L)) =
      Set.range (Valued.v : Valuation L Γ) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a, rfl⟩
    exact ⟨algebraMap K L a, rfl⟩
  rintro _ ⟨x, rfl⟩
  by_cases hx : x = 0
  · exact ⟨0, by rw [hx, map_zero, map_zero]⟩
  have h := (Valuation.pos_iff (Valued.v : Valuation L Γ)).mpr hx
  obtain ⟨c, hc⟩ := hd.exists_mem_open ((isOpen_lt_value x).preimage
      (continuous_id.sub (continuous_const (y := x))))
    ⟨x, show Valued.v (x - x) < Valued.v x by rw [sub_self, map_zero]; exact h⟩
  exact ⟨c, Valuation.map_eq_of_sub_lt (Valued.v : Valuation L Γ) hc⟩

variable [HenselianLocalRing ↥((Valued.v : Valuation L Γ).valuationSubring.comap
    (algebraMap K L))] (hd : DenseRange (algebraMap K L))
    {M : Type*} [Field M] [Algebra K M] [FiniteDimensional K M] (i : M →ₐ[K] L)

open ValuationTheory.DiscreteValuationField.Valuation in
private theorem trace_le_one (y : M) (hy : Valued.v (i y) ≤ 1) :
    Valued.v (algebraMap K L (Algebra.trace K M y)) ≤ 1 := by
  let V := (Valued.v : Valuation L Γ).valuationSubring
  let R := V.comap (algebraMap K L)
  let S := V.comap i.toRingHom
  have : R.valuation.HasExtension S.valuation := by
    apply hasExtension_valuation_of_valuationSubring_pullback
    intro x
    rw [ValuationSubring.valuationSubring_valuation]
    change i (algebraMap K M x) ∈ V ↔ algebraMap K L x ∈ V
    rw [i.commutes]
  have hi : IsIntegral R y := by
    change y ∈ (integralClosure R M).toSubring
    rw [← valuationSubring_eq_integralClosure_of_henselianRing R S.valuation,
      ValuationSubring.valuationSubring_valuation]
    exact hy
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (Algebra.isIntegral_trace (L := K) hi)
  rw [← hr]
  exact r.property

include hd in
/-- The trace is contractive inside an extension with dense Henselian base. -/
theorem valuation_trace_le_of_denseRange (y : M) :
    Valued.v (algebraMap K L (Algebra.trace K M y)) ≤ Valued.v (i y) := by
  by_cases hy : y = 0
  · simp only [hy, map_zero, le_refl]
  have h : 0 < Valued.v (i y) :=
    (Valuation.pos_iff _).mpr (map_ne_zero_of_mem_nonZeroDivisors i i.injective
      (mem_nonZeroDivisors_of_ne_zero hy))
  have hmem : Valued.v (i y) ∈ Set.range (Valued.v : Valuation L Γ) := ⟨i y, rfl⟩
  rw [← range_valuation_comap_of_denseRange hd] at hmem
  obtain ⟨c, he⟩ := hmem
  change Valued.v (algebraMap K L c) = Valued.v (i y) at he
  have htrace : Algebra.trace K M (y / algebraMap K M c) = Algebra.trace K M y / c := by
    rw [div_eq_inv_mul, ← map_inv₀, ← Algebra.smul_def, map_smul, smul_eq_mul, div_eq_inv_mul]
  have hle := trace_le_one i (y / algebraMap K M c) (by
    rw [map_div₀, i.commutes, map_div₀, he, div_le_one₀ h])
  rwa [htrace, map_div₀, map_div₀, he, div_le_one₀ h] at hle

include hd in
private theorem trace_retraction_eq [Algebra.IsSeparable K M] (x : M) :
    ∃ c : K, algebraMap K L c = i x := by
  obtain ⟨b, hb⟩ := Algebra.trace_surjective K M 1
  let t := Algebra.trace K M (b * x)
  refine ⟨t, ?_⟩
  by_contra hne
  let z := algebraMap K L t - i x
  have hz : 0 < Valued.v z := (Valuation.pos_iff _).mpr (sub_ne_zero.mpr hne)
  have ho := isOpen_lt_value z
  obtain ⟨a, ha, ha'⟩ := hd.exists_mem_open
    ((ho.preimage (continuous_const.sub continuous_id)).inter
      (ho.preimage (continuous_const.mul (continuous_const.sub continuous_id))))
    ⟨i x, show Valued.v (i x - i x) < Valued.v z by rw [sub_self, map_zero]; exact hz,
      show Valued.v (i b * (i x - i x)) < Valued.v z by
        rw [sub_self, mul_zero, map_zero]; exact hz⟩
  have he : Algebra.trace K M (b * (x - algebraMap K M a)) = t - a := by
    rw [mul_sub, map_sub, mul_comm b (algebraMap K M a), ← Algebra.smul_def,
      map_smul, hb, smul_eq_mul, mul_one]
  have hle := valuation_trace_le_of_denseRange hd i (b * (x - algebraMap K M a))
  rw [he, map_sub, map_mul i, map_sub i, i.commutes] at hle
  change Valued.v (i x - algebraMap K L a) < Valued.v z at ha
  have hlt := Valuation.map_sub_lt (Valued.v : Valuation L Γ) (hle.trans_lt ha') ha
  rw [sub_sub_sub_cancel_right] at hlt
  exact (lt_irrefl (Valued.v z)) hlt

include hd in
/-- In any valued extension a dense Henselian subfield is relatively
separably closed. -/
theorem separableClosure_eq_bot_of_denseRange :
    separableClosure K L = ⊥ := by
  apply bot_unique
  intro x hx
  have hs := mem_separableClosure_iff.mp hx
  have := adjoin.finiteDimensional hs.isIntegral
  have := (isSeparable_adjoin_simple_iff_isSeparable K L).mpr hs
  exact mem_bot.mpr (trace_retraction_eq hd K⟮x⟯.val ⟨x, mem_adjoin_simple_self K x⟩)

end ValuationTheory.Henselian
