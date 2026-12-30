/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.FiniteDetection
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ReciprocityDensity
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HorizontalCharacter
import Nyll.EtaleFundamentalGroups.Frobenius.PullbackKernel
import Nyll.ProCGroups.Abelian.FiniteTestExtension

/-! # Arithmetic descent from a connected finite étale cover -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale ProCGroups.Abelian
open ProCGroups.ProC ProCGroups.ProC.OpenNormalSubgroup

variable {X : Scheme.{u}} [IsIntegral X] [IsAffine X] [IsNormal X]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] [IsDominant p]
    (hr : ∀ x : closedPoints X, IsRegularLocalRing (X.presheaf.stalk x.val))
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)
    (W : FiniteEtale X) [ConnectedSpace W.left]

variable {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (φ : Classes p →+ T) (hφ : Continuous φ)

local notation "Ab" => TopologicalAbelianization.mk
local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "ρ" => reciprocity p z

include hφ hr

/-- No prior order bound on the discrete character is needed. The marked
horizontal test detects its value together with the corresponding finite
abelianized fundamental group quotient. -/
theorem corresponds_of_lifts
    (hw : ∀ {F : Type u} [Field F] [Finite F] (v : Spec (.of F) ⟶ W.left),
      φ (fieldClass p (v ≫ W.hom)) = 0) :
    Corresponds ρ φ.ker := by
  obtain ⟨N, hN⟩ := exists_pullback_kernel_test z W
  let δ := quotientProj N
  let r := (TopologicalAbelianization.map δ).toMonoidHom.toAdditive
  have hr' : Continuous r := (TopologicalAbelianization.map δ).continuous
  have : DiscreteTopology (TopologicalAbelianization (π₁ᵉᵗ(z) ⧸ N.toSubgroup)) :=
    QuotientGroup.discreteTopology (isOpen_discrete _)
  have : CompactSpace (Additive Π) := inferInstanceAs (CompactSpace Π)
  refine corresponds_of_comap_le ρ φ.ker (dense_reciprocity p z)
    ⟨r.ker, (isOpen_discrete {0}).preimage hr'⟩ ?_
  intro a ha
  change r (ρ a) = 0 at ha
  let θ := φ.prod (r.comp ρ)
  have hθ : Continuous θ := hφ.prodMk (hr'.comp (continuous_reciprocity p z))
  obtain ⟨C, hn, hC, hi⟩ := exists_inert_detecting p hr θ hθ δ (quotientProj_surjective N)
    (Set.finite_singleton (θ a)) (Set.singleton_subset_iff.mpr ⟨a, rfl⟩)
  let j := C.inclusion
  let u := push C.base p j
  obtain ⟨b, hb⟩ := hC (Set.mem_singleton (θ a))
  have hb₁ : φ (u b) = φ a := congrArg Prod.fst hb
  have hb₂ : r (ρ (u b)) = 0 := (congrArg Prod.snd hb).trans ha
  let w := C.normalized.algClosedPointHom (genericPoint _)
  obtain ⟨s⟩ := nonempty_fiber_iso (w ≫ j) z
  let V := (pullback j).obj W
  obtain ⟨hV, hker⟩ := hN j hi
  have : ConnectedSpace V.left := hV
  let y := V.left.algClosedPointHom (Classical.arbitrary _)
  let k : V.left ⟶ W.left := Limits.pullback.fst W.hom j
  have hk : k ≫ W.hom = V.hom ≫ j := Limits.pullback.condition
  have hv {F : Type u} [Field F] [Finite F] (v : Spec (.of F) ⟶ V.left) :
      φ.comp u (fieldClass C.base (v ≫ V.hom)) = 0 := by
    unfold u
    rw [AddMonoidHom.comp_apply, push_fieldClass, Category.assoc, ← hk, ← Category.assoc]
    exact hw _
  obtain ⟨χ, he, hχ⟩ := exists_horizontal_character C.base w V (φ.comp u)
    (hφ.comp (continuous_push _ _ _)) C.dimension_normalized.le hn y hv
  obtain ⟨g, hg⟩ := TopologicalAbelianization.surjective_mk _ (reciprocity C.base w b).toMul
  let f := pullbackQuotient δ j w s
  let η := χ.toMultiplicativeRight.comp (Ab _)
  have h₁ : f.toMonoidHom.ker ≤ η.ker := by
    intro c hc
    obtain ⟨t, ht⟩ := hker w s y c hc
    change Multiplicative.ofAdd (χ (Additive.ofMul (Ab _ c))) = 1
    rw [← ht, hχ]
    rfl
  have h₂ : Ab _ (f g) = 1 := by
    have ht : Ab _ (s.conjAut (fundamentalGroupHom j w g)) = (ρ (u b)).toMul := by
      rw [← abelianFundamentalGroupHom_mk w j z s, hg]
      exact reciprocity_push C.base p j w z b
    change TopologicalAbelianization.map δ (Ab _ (s.conjAut (fundamentalGroupHom j w g))) = 1
    rw [ht]
    exact congrArg Additive.toMul hb₂
  have h := eq_one_of_discrete_abelian_test f.toMonoidHom (hi w s) η h₁ g h₂
  change φ a = 0
  rw [← hb₁, ← AddMonoidHom.comp_apply, ← he]
  change χ (Additive.ofMul (reciprocity C.base w b).toMul) = 0
  rw [← hg]
  exact congrArg Multiplicative.toAdd h

/-- A discrete character trivial on all points lifted to a connected
finite étale cover extends uniquely across arithmetic reciprocity. -/
theorem existsUnique_character_of_lifts
    (hw : ∀ {F : Type u} [Field F] [Finite F] (v : Spec (.of F) ⟶ W.left),
      φ (fieldClass p (v ≫ W.hom)) = 0) :
    ∃! ψ : Additive Π →+ T, Continuous ψ ∧ ψ.comp ρ = φ := by
  have ho : IsOpen (φ.ker : Set (Classes p)) := (isOpen_discrete {0}).preimage hφ
  have := QuotientAddGroup.discreteTopology ho
  exact (corresponds_of_lifts p hr z W φ hφ hw).existsUnique_extension φ (dense_reciprocity p z)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
