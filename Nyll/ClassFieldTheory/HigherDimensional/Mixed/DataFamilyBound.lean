/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataResidueBound
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataSplitFibre
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SplitExponent
import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFrobeniusBound
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.LocalCompleteIntersection.RegularSchemes

/-! # Uniform primary bounds on open families for unlabelled abelian data -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {X S A : Scheme.{u}} [IsIntegral X] [IsIntegral S] [IsIntegral A]
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 S)
    {D : SplittingRule A} {ℓ d : ℕ} (h : AbelianDatum (j ≫ f ≫ r) D)
    (hS : IsRegular S) (hℓ : ℓ.Prime) (hp : D.IsPrimary ℓ) (ht : (D.pull s).Trivial)
    (hb : (HasSplitBoundary f j ∧ IsUnit (ℓ : Γ(S, ⊤))) ∨
      ∀ {E : Type u} [Field E] [Finite E] (w : Spec (.of E) ⟶ S), FibreLabel f j D w 1)

include hs h hS hℓ hp ht hb in
theorem AbelianDatum.bound_of_family_quotient
    (z : Spec (.of Ω) ⟶ A)
    (H : HasFrobeniusBoundQuotient.{u, u + 1} f ((z ≫ j) ≫ f) ℓ d) :
    ∃ m : ℕ, D.Exponent (ℓ ^ m) := by
  obtain ⟨Q, _, _, _, _, δ, c, hδ, hbound⟩ := H
  let g := (fundamentalGroupHom f (z ≫ j)).comp (fundamentalGroupHom j z)
  let ρ := δ.comp g
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have hA := isRegular_of_smooth (j ≫ f) inferInstance hS
  have : Surjective f := ⟨fun y ↦ ⟨j (s y), congrArg (fun v ↦ v y) hs⟩⟩
  have : IsDominant j := j.isDominant_of_isOpenImmersion
  obtain ⟨a, ha⟩ := (hδ.comp (open_family_surjective r f j hS z)) c
  have he {E : Type u} [Field E] [Finite E] (t : Spec (.of E) ⟶ A) (γ : π₁ᵉᵗ(z))
      (hγ : IsFieldFrobenius z t γ) (hc : γ ∈ ρ ⁻¹' {c})
      {m : ℕ} (hu : FibreLabel f j D ((t ≫ j) ≫ f) m) : D.After (ℓ ^ d * m) t := by
    have hc' : δ (g γ) = c := hc
    obtain ⟨Y, _, q, _, _, _, i, u, _, T, _, _, _, χ, b, hi, hv, _, _, hχ, -, hd, -, hm⟩ :=
      exists_data_fibre_character r f j D s hs h.points ht t hu
    obtain ⟨n, hn⟩ := hm ℓ hℓ hp
    exact (hd _).mpr ((hbound T).arithmetic (L := AlgebraicClosure E)
      ((t ≫ j) ≫ f) _ ((hγ.map j).map f) (hc' ▸ IsConj.refl _) q i hi u hv χ hχ n hn b)
  have ho : IsOpen (ρ ⁻¹' {c}) := (isOpen_discrete _).preimage ρ.continuous
  rcases hb with ⟨hspl, hu⟩ | hU
  · have huA : IsUnit (ℓ : Γ(A, ⊤)) := by
      simpa only [map_natCast] using hu.map (j ≫ f).appTop.hom
    apply h.bound_of_residue_multiple (z := z) hA hℓ hp huA (d := d) _ ho ⟨a, ha⟩
    intro E _ _ t γ hγ hc
    exact he t γ hγ hc (h.split_fibre r f j hspl hℓ hu hp _)
  · apply h.bound_of_open (z := z) hA hℓ hp _ ho ⟨a, ha⟩ (pow_pos hℓ.pos d)
    intro E _ _ t γ hγ hc
    simpa only [mul_one] using he t γ hγ hc (hU _)

open CategoryTheory.Limits

include hs h hS hℓ hp ht hb in
/-- A primary datum trivial along the section has bounded exponent if
its fibre labels extend, or the boundary is split and the prime is invertible. -/
theorem AbelianDatum.bound_of_family : ∃ m : ℕ, D.Exponent (ℓ ^ m) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  have hf (V : S.Opens) (_hv : genericPoint S ∈ V) [IsIntegral V.toScheme] :
      IsNormalIntegral V.toScheme ∧ ∃ a : V.toScheme, Finite (V.toScheme.residueField a) := by
    have := (V.ι ≫ r).arithmetic_jacobson
    obtain ⟨a, _, h⟩ := nonempty_inter_closedPoints
      (Set.univ_nonempty (α := V.toScheme)) isClosed_univ.isLocallyClosed
    have := isNormal_of_isRegular _ (hS.restrict V)
    exact ⟨IsNormalIntegral.of_stalks _ (IsNormal.stalk_normal (X := V.toScheme)),
      a, (V.ι ≫ r).arithmetic_finite_residueField ⟨a, h⟩⟩
  obtain ⟨U, hU, ha, _, _, d, H⟩ :=
    Curves.exists_curve_family_frobenius_bound_of_dense_finite_residue.{u, u + 1} f ℓ hf
  have : IsDominant U.ι := AlgebraicGeometry.Opens.isDominant_ι (U.isOpen.dense ⟨_, hU⟩)
  have : IsAffine U.toScheme := ha
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := isIntegral_of_isOpenImmersion (pullback.snd U.ι f)
  let g := pullback.fst U.ι f
  let i := pullback.snd U.ι f
  let l := pullback.snd j i
  let e := pullback.fst j i
  let t := pullback.lift (𝟙 _) (U.ι ≫ s ≫ j) (f := U.ι) (g := f)
    (by rw [Category.id_comp, Category.assoc, Category.assoc, hs, Category.comp_id])
  have htg : t ≫ g = 𝟙 _ := pullback.lift_fst _ _ _
  let u := pullback.lift (U.ι ≫ s) t (f := j) (g := i)
    ((Category.assoc ..).trans (pullback.lift_snd _ _ _).symm)
  have hu : u ≫ l ≫ g = 𝟙 _ := by
    rw [← Category.assoc, show u ≫ l = t from pullback.lift_snd _ _ _, htg]
  have : Nonempty ↥(pullback j i) := Nonempty.map u inferInstance
  have := isIntegral_of_isOpenImmersion l
  let z := (pullback j i).algClosedPointHom (Classical.arbitrary ↥(pullback j i))
  have ht' : ((D.pull e).pull u).Trivial := by
    rw [SplittingRule.pull_comp, show u ≫ e = U.ι ≫ s from pullback.lift_fst _ _ _,
      ← SplittingRule.pull_comp]
    exact fun w => ht (w ≫ U.ι)
  have h' := h.pull (l ≫ g ≫ U.ι ≫ r) e
  obtain ⟨n, hn⟩ := h'.bound_of_family_quotient (U.ι ≫ r) g l u hu (hS.restrict U) hℓ
    (SplittingRule.IsPrimary.pull hp e) ht' (by
      rcases hb with ⟨hspl, hunit⟩ | hU
      · exact Or.inl ⟨hspl.change (IsPullback.of_hasPullback U.ι f).flip
          (IsPullback.of_hasPullback j i), by
            simpa only [map_natCast] using hunit.map U.ι.appTop.hom⟩
      · exact Or.inr (fun w => FibreLabel.change r f j
          (IsPullback.of_hasPullback U.ι f).flip (IsPullback.of_hasPullback j i) w (hU _)))
    z (H t htg ((z ≫ l) ≫ g))
  have hA := isRegular_of_smooth (j ≫ f) inferInstance hS
  obtain ⟨v, hv⟩ := Set.range_nonempty e
  refine ⟨n, h.toIsCoveringDatum.exponent_of_open hA e.opensRange
    ((genericPoint_specializes v).mem_open e.opensRange.isOpen hv) ?_⟩
  intro F _ _ x hx
  let y := IsOpenImmersion.lift e x hx
  have hy : y ≫ e = x := IsOpenImmersion.lift_fac _ _ _
  rw [← hy, ← SplittingRule.after_pull]
  exact hn y

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
