/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataFibre
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SplitFibre

/-! # Ramification of an abelian covering datum along split fibre boundaries -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {E : Type u} [Field E] [Finite E]
    {X S A : Scheme.{u}}
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]

variable {D : SplittingRule A}

include r in
omit [QuasiCompact r] [LocallyOfFiniteType r] [QuasiCompact j] [IsProper f]
  [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] [IsOpenImmersion j] in
theorem FibreLabel.change {X' A' S' : Scheme.{u}} {f' : X' ⟶ S'} {j' : A' ⟶ X'}
    {b : S' ⟶ S} {m : X' ⟶ X} {e : A' ⟶ A}
    (hf : IsPullback m f' f b) (hj : IsPullback e j' j m)
    (w : Spec (.of E) ⟶ S') {n : ℕ} (h : FibreLabel f j D (w ≫ b) n) :
    FibreLabel f' j' (D.pull e) w n := by
  intro Y V q i sq a _ l _ sl _ _
  have si := sq.paste_horiz hf
  have sa := sl.paste_horiz hj
  have := isFinite_fieldPoint r (w ≫ b)
  have : IsFinite (i ≫ m) :=
    MorphismProperty.of_isPullback (P := @IsFinite) si.flip inferInstance
  have : IsFinite (a ≫ e) :=
    MorphismProperty.of_isPullback (P := @IsFinite) sa.flip inferInstance
  rw [SplittingRule.pull_comp]
  exact h q _ si _ l sa

attribute [local instance] IsVariety.toIsIntegral

theorem AbelianDatum.split_fibre
    (H : AbelianDatum (j ≫ f ≫ r) D) (h : HasSplitBoundary f j) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hu : IsUnit (ℓ : Γ(S, ⊤))) (hp : D.IsPrimary ℓ)
    (w : Spec (.of E) ⟶ S) : FibreLabel f j D w (Nat.card E - 1) := by
  intro Y V q i sq a _ l _ sl _ _
  obtain ⟨L⟩ := H.vertical_label (l ≫ q) a
  obtain ⟨n, hn⟩ := L.primary_bound hℓ (SplittingRule.HasPoints.pull H.points a)
    (SplittingRule.IsPrimary.pull hp a)
  refine ⟨L, ?_⟩
  intro x hx
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := Smooth.geometricallyIntegral_of_geometricallyConnected f
  have : GeometricallyIntegral q :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) sq inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : SmoothOfRelativeDimension 1 q :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) sq inferInstance
  have : IsProper q := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  have h₁ := nsmul_curveUnits_of_split q l q (h.change sq sl) hx
  let ψ := L.label
  have he : ℓ ≠ ringChar E := fun h ↦
    (isUnit_field_of_global hu w).ne_zero (by rw [h, ringChar.Nat.cast_ringChar])
  have hw : curveWild (l ≫ q) ≤ ψ.ker := by
    have ho : IsOpen (ψ.ker : Set (CurveClasses (l ≫ q))) :=
      (isOpen_discrete ({0} : Set L.Values)).preimage L.continuous
    apply (curveWild_le_iff _ _ ho).mpr
    intro b _
    refine ⟨_, ((Nat.coprime_primes hℓ (CharP.prime_ringChar E)).mpr he).pow_left n, ?_⟩
    rw [AddMonoidHom.mem_ker, map_nsmul]
    exact hn b
  have hr : ψ ((Nat.card E - 1) • x) = 0 := hw h₁
  rw [map_nsmul] at hr
  exact hr

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
