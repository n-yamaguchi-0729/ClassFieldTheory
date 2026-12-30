/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenSection
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenFamilyExponent
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.OpenFamilyTrivialization
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth

/-! # Uniform étale trivialization on a pointed open curve family -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] [Finite k] {X S A B V : Scheme.{u}}
    {T : Type v} [AddCommGroup T] [TopologicalSpace T]

/-- A single étale neighbourhood simultaneously kills the characters
with values satisfying `P`, unramified on vertical curves and trivial
along the section. -/
def UniformVertical (p : A ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    [IsSeparated p] (g : A ⟶ S) (s : S ⟶ A) (P : T → Prop) : Prop :=
  ∃ (D : Scheme.{u}) (a : D ⟶ A), IsIntegral D ∧ Etale a ∧ QuasiCompact a ∧
    ∀ θ : Classes p →+ T, Continuous θ → VerticalUnits p θ g →
      (∀ {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ S),
        θ (fieldClass p (w ≫ s)) = 0) →
      (∀ c, P (θ c)) → ∀ {E : Type u} [Field E] [Finite E] (y : Spec (.of E) ⟶ D),
        θ (fieldClass p (y ≫ a)) = 0

variable [DiscreteTopology T]

theorem UniformVertical.of_change
    (p : A ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (g : A ⟶ S) (s : S ⟶ A) (P : T → Prop)
    (q : V ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (l : V ⟶ B) (t : B ⟶ V) (e : V ⟶ A) [Etale e] [QuasiCompact e] (b : B ⟶ S)
    (hp : e ≫ p = q) (he : e ≫ g = l ≫ b) (ht : t ≫ e = b ≫ s)
    (h : UniformVertical q l t P) : UniformVertical p g s P := by
  obtain ⟨D, a, _, _, _, h⟩ := h
  refine ⟨D, a ≫ e, inferInstance, inferInstance, inferInstance, ?_⟩
  intro θ hc hu hσ hv E _ _ y
  let m := mapClasses q p e hp
  have hk : VerticalUnits q (θ.comp m) l := VerticalUnits.comp p θ hc q e hp hu l b he
  have hh {F : Type u} [Field F] [Finite F] (w : Spec (.of F) ⟶ B) :
      (θ.comp m) (fieldClass q (w ≫ t)) = 0 := by
    rw [AddMonoidHom.comp_apply, show m = mapClasses q p e hp from rfl,
      mapClasses_fieldClass, Category.assoc, ht, ← Category.assoc]
    exact hσ _
  rw [← Category.assoc, ← mapClasses_fieldClass q p e hp]
  exact h (θ.comp m) (hc.comp (continuous_mapClasses _ _ _ _)) hk hh (fun x => hv (m x)) y

variable [IsIntegral S] (r : S ⟶ Spec (.of k)) [Smooth r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j] (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 S)
    (ht : IsAddTorsion T)

include hs in
omit [IsIntegral S] [GeometricallyConnected f] in
private theorem uniform_of_shrink (P : T → Prop) (U : S.Opens) [IsAffine U.toScheme]
    [IsIntegral U.toScheme]
    (h : let g := pullback.fst U.ι f
         let l := pullback.snd j (pullback.snd U.ι f)
         ∀ (t : U.toScheme ⟶ pullback j (pullback.snd U.ι f)), t ≫ l ≫ g = 𝟙 _ →
           UniformVertical (l ≫ g ≫ U.ι ≫ r) (l ≫ g) t P) :
    UniformVertical (j ≫ f ≫ r) (j ≫ f) s P := by
  let g := pullback.fst U.ι f
  let i := pullback.snd U.ι f
  let l := pullback.snd j i
  let e := pullback.fst j i
  obtain ⟨t, h₁, h₂⟩ := exists_lifted_open_section f j U.ι (U.ι ≫ s)
    (by rw [Category.assoc, hs, Category.comp_id])
  have he : e ≫ j ≫ f = (l ≫ g) ≫ U.ι := by
    rw [← Category.assoc, pullback.condition, Category.assoc, ← pullback.condition,
      Category.assoc]
  have hq : e ≫ j ≫ f ≫ r = l ≫ g ≫ U.ι ≫ r := by
    rw [← Category.assoc j, ← Category.assoc, he, Category.assoc, Category.assoc]
  have : QuasiCompact U.ι := QuasiCompact.of_comp U.ι r
  exact UniformVertical.of_change _ _ _ _ _ _ _ e U.ι hq he h₂ (h t h₁)

include hs ht in
/-- The change of the total space is independent of the character. -/
theorem uniformVertical_bounded (n : ℕ) [NeZero n] :
    UniformVertical (j ≫ f ≫ r) (j ≫ f) s (fun a : T => n • a = 0) := by
  obtain ⟨U, hU, ha, _, V, _, h⟩ := exists_uniform_trivializer_of_proper_smooth_curve f n
  have : IsAffine U.toScheme := ha
  have : Nonempty U.toScheme := ⟨⟨_, hU⟩⟩
  have := isIntegral_of_isOpenImmersion U.ι
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := isIntegral_of_smooth_of_preconnectedSpace (pullback.fst U.ι f ≫ U.ι ≫ r)
  apply uniform_of_shrink r f j s hs _ U
  dsimp only
  intro t ht'
  have : Nonempty ↥(Limits.pullback j (pullback.snd U.ι f)) := Nonempty.map t inferInstance
  obtain ⟨D, a, hD, he, hq, hk⟩ := exists_uniform_vertical_cover (U.ι ≫ r)
    (pullback.fst U.ι f) (pullback.snd j (pullback.snd U.ι f)) t ht' ht n V h
  exact ⟨D, a, hD, he, hq, fun θ _ => hk θ⟩

include hs ht in
private theorem uniformVertical_of_bound [IsIntegral X] [Nonempty A]
    {ℓ d : ℕ} (hℓ : ℓ.Prime)
    (h : ∀ (a : S ⟶ X), a ≫ f = 𝟙 _ →
      ∀ {Ω : Type u} [Field Ω] [IsSepClosed Ω] (b : Spec (.of Ω) ⟶ S),
        HasFrobeniusBoundQuotient.{u, v} f b ℓ d) :
    UniformVertical (j ≫ f ≫ r) (j ≫ f) s (fun a : T => ∃ m : ℕ, ℓ ^ m • a = 0) := by
  have := isIntegral_of_isOpenImmersion j
  let z := A.algClosedPointHom (Classical.arbitrary A)
  have hb := h (s ≫ j) ((Category.assoc _ _ _).trans hs) ((z ≫ j) ≫ f)
  obtain ⟨n, hn, hn'⟩ := exists_uniform_vertical_exponent r f j s hs ht hℓ z hb
  have : NeZero n := ⟨hn.ne'⟩
  obtain ⟨D, a, hD, he, hq, hk⟩ := uniformVertical_bounded r f j s hs ht n
  exact ⟨D, a, hD, he, hq, fun θ hc hu hσ hp => hk θ hc hu hσ (hn' θ hc hu hσ hp)⟩

include hs ht in
/-- For a given prime there is one étale neighbourhood working for
all primary characters, even with no prescribed exponent. -/
theorem uniformVertical_primary {ℓ : ℕ} (hℓ : ℓ.Prime) :
    UniformVertical (j ≫ f ≫ r) (j ≫ f) s (fun a : T => ∃ m : ℕ, ℓ ^ m • a = 0) := by
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨U, _, ha, _, _, d, h⟩ := Curves.exists_curve_family_frobenius_bound.{u, v} r f ℓ
  have : IsAffine U.toScheme := ha
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have := isIntegral_of_smooth_of_preconnectedSpace (pullback.fst U.ι f ≫ U.ι ≫ r)
  apply uniform_of_shrink r f j s hs _ U
  dsimp only
  intro t ht'
  have : Nonempty ↥(Limits.pullback j (pullback.snd U.ι f)) := Nonempty.map t inferInstance
  exact uniformVertical_of_bound (U.ι ≫ r) (pullback.fst U.ι f)
    (pullback.snd j (pullback.snd U.ι f)) t ht' ht hℓ h

end HigherDimensionalClassFieldTheory.Wiesend
