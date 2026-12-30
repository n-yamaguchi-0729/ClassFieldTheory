/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.OpenFibre
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.SplitCurveUnits

/-! # Primary characters and split boundary on a vertical fibre -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

theorem isUnit_field_of_global {S : Scheme.{u}} {n : ℕ} (hn : IsUnit (n : Γ(S, ⊤)))
    {E : Type u} [Field E] (w : Spec (.of E) ⟶ S) : IsUnit (n : E) := by
  let φ : Γ(S, ⊤) →+* E := (w.appTop ≫ (Scheme.ΓSpecIso (.of E)).hom).hom
  simpa only [map_natCast] using hn.map φ

variable {E : Type u} [Field E] [Finite E]
    {X S A : Scheme.{u}}
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (θ : Classes (j ≫ f ≫ r) →+ T)

/-- The order of the residue units kills the entire ramification
of an ℓ-primary character on this fibre when ℓ is invertible. -/
theorem fibreUnits_nsmul_of_split (h : HasSplitBoundary f j) {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hu : IsUnit (ℓ : Γ(S, ⊤))) (hc : Continuous θ)
    (hp : ∀ a, ∃ m : ℕ, ℓ ^ m • θ a = 0) (w : Spec (.of E) ⟶ S) :
    FibreUnits r f j ((Nat.card E - 1) • θ) w := by
  intro Y V q i sq a _ l _ sl _ _ x hx
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := Smooth.geometricallyIntegral_of_geometricallyConnected f
  have : GeometricallyIntegral q :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral) sq inferInstance
  have := GeometricallyIntegral.isIntegral_of_subsingleton q
  have : SmoothOfRelativeDimension 1 q :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) sq inferInstance
  have : IsProper q := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  have h₁ := nsmul_curveUnits_of_split q l q (h.change sq sl) hx
  let ψ := restrictCurve (j ≫ f ≫ r) θ (l ≫ q) a
  have he : ℓ ≠ ringChar E := fun h ↦
    (isUnit_field_of_global hu w).ne_zero (by rw [h, ringChar.Nat.cast_ringChar])
  have hw : curveWild (l ≫ q) ≤ ψ.ker := by
    have ho : IsOpen (ψ.ker : Set (CurveClasses (l ≫ q))) :=
      (isOpen_discrete ({0} : Set T)).preimage (continuous_restrictCurve _ _ _ _ hc)
    apply (curveWild_le_iff _ _ ho).mpr
    intro b _
    obtain ⟨n, hn⟩ := hp (fromVerticalCurve (j ≫ f ≫ r) (l ≫ q) a b)
    refine ⟨_, ((Nat.coprime_primes hℓ (CharP.prime_ringChar E)).mpr he).pow_left n, ?_⟩
    rw [AddMonoidHom.mem_ker, map_nsmul]
    exact hn
  have hr : ψ ((Nat.card E - 1) • x) = 0 := hw h₁
  rw [map_nsmul] at hr
  exact hr

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
