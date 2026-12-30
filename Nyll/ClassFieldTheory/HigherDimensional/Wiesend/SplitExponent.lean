/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ResidueExponent
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.SplitFibre
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenFamilyExponent
import Nyll.ClassFieldTheory.HigherDimensional.Curves.FamilyFrobenius
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
import Nyll.EtaleFundamentalGroups.GeometricFiber.ArithmeticFrobeniusBound

/-! # The exponent estimate on a split open family -/

public section

universe u v

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X S A : Scheme.{u}} [IsIntegral X] [IsIntegral S] [IsIntegral A]
    (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 S)
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (θ : Classes (j ≫ f ≫ r) →+ T) {ℓ d : ℕ}
    (hp : ∀ a, ∃ m : ℕ, ℓ ^ m • θ a = 0)
    (hσ : ∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ S),
      θ (fieldClass (j ≫ f ≫ r) (w ≫ s)) = 0)

include hs ht hp hσ in
/-- The split boundary contributes a factor of the order of the
residue units before the Frobenius congruence is imposed. -/
theorem exists_split_exponent_of_bound (hℓ : ℓ.Prime) (hθ : Continuous θ)
    (hw : wildSubgroup (j ≫ f ≫ r) ≤ θ.ker) (hb : HasSplitBoundary f j)
    (z : Spec (.of Ω) ⟶ A)
    (h : HasFrobeniusBoundQuotient.{u, v} f ((z ≫ j) ≫ f) ℓ d) :
    ∃ m : ℕ, ∀ a, ℓ ^ m • θ a = 0 := by
  obtain ⟨Q, _, _, _, _, δ, c, hδ, hbound⟩ := h
  let g := (fundamentalGroupHom f (z ≫ j)).comp (fundamentalGroupHom j z)
  let ρ := δ.comp g
  have hd := positive_open_family_dim r f j
  obtain ⟨a, ha⟩ := (hδ.comp (open_family_surjective r f j z)) c
  refine exists_exponent_of_residue_multiple (j ≫ f ≫ r) z ht θ hθ hp (d := d) hd hℓ
    (ρ ⁻¹' {c}) ((isOpen_discrete _).preimage ρ.continuous) ⟨a, ha⟩ ?_
  intro E _ _ t γ hγ hc
  have hc' : δ (g γ) = c := hc
  let N := Nat.card E - 1
  have hp' (a) : ∃ m : ℕ, ℓ ^ m • (N • θ) a = 0 := by
    obtain ⟨m, hm⟩ := hp a
    exact ⟨m, (smul_comm (ℓ ^ m) N (θ a)).trans (by rw [hm, smul_zero])⟩
  have hσ' {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ S) :
      (N • θ) (fieldClass (j ≫ f ≫ r) (w ≫ s)) = 0 := by
    rw [AddMonoidHom.smul_apply, hσ, smul_zero]
  exact nsmul_zero_of_fibreUnits r f j s hs ht (N • θ) hp' hσ' (hbound _) t _
    ((hγ.map j).map f) (hc' ▸ IsConj.refl _) (fibreUnits_nsmul_of_split r f j θ hb hw _)

open CategoryTheory.Limits

include hs ht hp hσ in
omit [IsIntegral X] in
/-- A tame primary character vanishing on the section of an open
family with split boundary has bounded exponent, for every prime. -/
theorem exists_split_exponent (hℓ : ℓ.Prime) (hθ : Continuous θ)
    (hw : wildSubgroup (j ≫ f ≫ r) ≤ θ.ker) (hb : HasSplitBoundary f j) :
    ∃ m : ℕ, ∀ a, ℓ ^ m • θ a = 0 := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨U, _, ha, _, _, d, h⟩ := Curves.exists_curve_family_frobenius_bound.{u, v} r f ℓ
  have : IsAffine U.toScheme := ha
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := isIntegral_of_smooth_of_preconnectedSpace (pullback.fst U.ι f ≫ U.ι ≫ r)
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
  have he : e ≫ j ≫ f ≫ r = l ≫ g ≫ U.ι ≫ r := by
    unfold e l i g
    rw [← Category.assoc, pullback.condition, Category.assoc, ← Category.assoc _ f,
      ← pullback.condition, Category.assoc]
  let M := mapClasses _ _ e he
  let ψ := θ.comp M
  have hw' : wildSubgroup (l ≫ g ≫ U.ι ≫ r) ≤ ψ.ker :=
    fun _ hx => hw (wildSubgroup_le_comap_mapClasses _ _ e he hx)
  have hb' := hb.change (IsPullback.of_hasPullback U.ι f).flip (IsPullback.of_hasPullback j i)
  have hσ' {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ U) :
      ψ (fieldClass (l ≫ g ≫ U.ι ≫ r) (w ≫ u)) = 0 := by
    unfold ψ M
    rw [AddMonoidHom.comp_apply, mapClasses_fieldClass, Category.assoc,
      show u ≫ e = U.ι ≫ s from pullback.lift_fst _ _ _, ← Category.assoc w]
    exact hσ (w ≫ U.ι)
  let z := (pullback j i).algClosedPointHom (Classical.arbitrary ↥(pullback j i))
  obtain ⟨n, hn⟩ := exists_split_exponent_of_bound (U.ι ≫ r) g l u hu ht ψ
    (fun a => hp (M a)) hσ' hℓ (hθ.comp (continuous_mapClasses _ _ _ _)) hw' hb' z
    (h t htg ((z ≫ l) ≫ g))
  refine ⟨n, fun a => DFunLike.congr_fun (show ℓ ^ n • θ = 0 from ?_) a⟩
  refine eq_of_open_fieldClass _ _ _ continuous_const e.opensRange (Set.range_nonempty e)
    ?_ ht (hθ.const_smul _)
  intro F _ _ x hx
  let y := IsOpenImmersion.lift e x hx
  have hy : y ≫ e = x := IsOpenImmersion.lift_fac _ _ _
  have h' := hn (fieldClass (l ≫ g ≫ U.ι ≫ r) y)
  unfold ψ M at h'
  rw [AddMonoidHom.comp_apply, mapClasses_fieldClass, hy] at h'
  exact h'

end HigherDimensionalClassFieldTheory.Wiesend
