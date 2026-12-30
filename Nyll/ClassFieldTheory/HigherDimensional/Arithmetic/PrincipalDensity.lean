/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Boundary
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.RayClass.Approximation

/-! # Simultaneous multiplicative approximation at the arithmetic boundary -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

variable (U : Set (HeightOneSpectrum (𝓞 K)))

local notation "I" => IdeleGroup K
local notation "C" => IdeleClassGroup K
local notation "V" => HeightOneSpectrum (𝓞 K)

open NumberField RayClass

local instance completionField (m : Modulus K) (i : ApproximationPlace m) :
    Field (approximationCompletion m i) := by
  cases i <;> simp only [approximationCompletion] <;> infer_instance

private def localValues (m : Modulus K) (a : Kˣ) :
    (i : ApproximationPlace m) → (approximationCompletion m i)ˣ
  | .inl v => IdeleGroup.finiteComponent v.val (IdeleGroup.principalIdele K a)
  | .inr w => IdeleGroup.infiniteComponent w (IdeleGroup.principalIdele K a)

private theorem dense_localValues (m : Modulus K) : DenseRange (localValues K m) := by
  let f : ∀ i : ApproximationPlace m, (approximationCompletion m i)ˣ →
      approximationCompletion m i := fun _ => Units.val
  have ho : IsOpenMap (Pi.map f) := by
    refine (IsOpenEmbedding.piMap (f := f) ?_).isOpenMap
    intro i
    cases i <;> exact IsOpenUnits.isOpenEmbedding_unitsVal
  intro y
  rw [mem_closure_iff]
  intro S hS hy
  obtain ⟨a, b, hb, hab⟩ := (denseRange_approximationEmbedding m).exists_mem_open (ho S hS)
    ((show S.Nonempty from ⟨y, hy⟩).image _)
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have ha : a ≠ 0 := by
    intro h
    have h₁ := congrFun hab (.inr w)
    change (b (.inr w)).val = (a : w.Completion) at h₁
    rw [h] at h₁
    exact Units.ne_zero _ (h₁.trans (by
        simp only [WithAbs.toAbs_zero, AbsoluteValue.Completion.coe_zero]))
  refine ⟨b, hb, Units.mk0 a ha, ?_⟩
  funext i
  apply Units.ext
  rw [← show (Pi.map f b) i = (b i).val from rfl, hab]
  cases i with
  | inl v => rfl
  | inr w => exact IdeleGroup.infiniteComponent_principalIdele (Units.mk0 a ha) w

/-- A single field element simultaneously approximates the missing finite
components and every infinite component, in the full unit-group topology. -/
theorem dense_principal_boundary (hU : (Uᶜ).Finite) :
    DenseRange (fun x : Kˣ =>
      (IdeleGroup.infinitePart (IdeleGroup.principalIdele K x),
        boundary K U (IdeleGroup.finiteCoordinates (IdeleGroup.principalIdele K x)))) := by
  classical
  let m := IdeleGroup.modulusOfFinset hU.toFinset
  have hm (v : V) : v ∈ m.finitePart.support ↔ v ∉ U := by
    rw [IdeleGroup.modulusOfFinset_support, Set.Finite.mem_toFinset]
    rfl
  let g : ((i : ApproximationPlace m) → (approximationCompletion m i)ˣ) →
      InfiniteIdeleGroup K × Boundary K U := fun a =>
    (ContinuousMulEquiv.piUnits.symm (fun w => a (.inr w)),
      fun v => a (.inl ⟨v.val, (hm v.val).mpr v.property⟩))
  have hc : Continuous g := by
    apply Continuous.prodMk
    · apply Continuous.comp ContinuousMulEquiv.piUnits.symm.continuous
      exact continuous_pi fun w => continuous_apply (Sum.inr w : ApproximationPlace m)
    · exact continuous_pi fun v => continuous_apply
        (Sum.inl ⟨v.val, (hm _).mpr v.property⟩ : ApproximationPlace m)
  have hs : Function.Surjective g := by
    rintro ⟨a, b⟩
    let x : (i : ApproximationPlace m) → (approximationCompletion m i)ˣ
      | .inl v => b ⟨v.val, (hm _).mp v.property⟩
      | .inr w => ContinuousMulEquiv.piUnits a w
    exact ⟨x, Prod.ext (ContinuousMulEquiv.symm_apply_apply _ _) rfl⟩
  have hd := hs.denseRange.comp (dense_localValues K m) hc
  convert hd using 1
  funext x
  exact Prod.ext (ContinuousMulEquiv.symm_apply_apply ContinuousMulEquiv.piUnits
    (IdeleGroup.infinitePart (IdeleGroup.principalIdele K x))).symm rfl

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
