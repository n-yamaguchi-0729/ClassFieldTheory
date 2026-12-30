/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Characters.Curves
public import Nyll.EtaleFundamentalGroups.Frobenius.FiniteQuotient
public import Nyll.EtaleFundamentalGroups.Frobenius.OpenCurve
public import Nyll.SchemeTheory.ProjectiveSpace.Bertini.MarkedCurveLift
public import Nyll.EtaleFundamentalGroups.GeometricFiber.OpenImmersionSurjective

/-! # Testing a Chow character on one marked curve -/

@[expose] public section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Surfaces

local notation "T" => AddCircle (1 : ℚ)
local notation "M" => Multiplicative T

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X U : Scheme.{u}} [IsIntegral U] {p : X ⟶ Spec (.of k)} [IsProper p]
    (χ : ChowZero p →+ T) (j : U ⟶ X) {z : Spec (.of Ω) ⟶ U}
    {G : Type v} [Group G] [TopologicalSpace G] (δ : π₁ᵉᵗ(z) →ₜ* G)

/-- A pair of values occurring at a single finite-field-valued point of the open. -/
def IsFrobeniusValue (d : G) (a : T) : Prop :=
  ∃ (E : Type u) (_ : Field E) (_ : Finite E) (x : Spec (.of E) ⟶ U)
    (g : π₁ᵉᵗ(z)), IsFieldFrobenius z x g ∧ δ g = d ∧
      χ (ChowZero.fieldPoint p (x ≫ j)) = a

variable [Smooth p] [GeometricallyIntegral p] (hp : IsProjectiveMorphism p)
    (hd : topologicalKrullDim X = ((2 : ℕ) : WithBot ℕ∞))
    [IsOpenImmersion j] [Finite G] [DiscreteTopology G]
    (hD : Dense (fieldFrobeniusElements z)) (hs : Function.Surjective δ)

include hp hd hD hs

/-- Restrict to a smooth proper curve passing through the prescribed points and
through representatives of every element of the quotient. Its open part gives a
compact group and a character. Their Frobenius values are dense, and every marked
point can still be tested after a field extension of one common degree. -/
theorem exists_curve_test {S : Set X} (hS : S.Finite) (m : ℕ) (hm : 0 < m) :
    let _ : TopologicalSpace T := ⊥
    ∃ (H : Type (u + 1)) (_ : Group H) (_ : TopologicalSpace H) (_ : CompactSpace H)
      (f : H →ₜ* G) (ψ : H →ₜ* M) (n : ℕ),
      0 < n ∧ n.Coprime (Nat.card G * m) ∧ Function.Surjective f ∧
      Dense {a | IsFrobeniusValue χ j δ (f a) (ψ a).toAdd} ∧
      (∀ {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X), Set.range x ⊆ S →
        ∃ a : H, (ψ a).toAdd = n • χ (ChowZero.fieldPoint p x)) ∧
      (∀ {E : Type u} [Field E] [Finite E] {x : Spec (.of E) ⟶ U} {g : π₁ᵉᵗ(z)},
        IsFieldFrobenius z x g → Set.range (x ≫ j) ⊆ S →
        ∃ a : H, IsConj (δ g ^ n) (f a) ∧
          (ψ a).toAdd = n • χ (ChowZero.fieldPoint p (x ≫ j))) := by
  intro τ
  obtain ⟨A, hA, hrep⟩ := exists_finite_frobenius_representatives δ hD hs
  let B := S ∪ j '' A
  obtain ⟨n, hn, cop, K, fld, fin, alg, C, q, i, -, hc, hq, hsm, -, -, hi, -, lift⟩ :=
    exists_smooth_projective_curve_lifting p hp hd (hS.union (hA.image j))
      (Nat.card G * m) (Nat.mul_pos Nat.card_pos hm)
  let V := Limits.pullback i j
  let r : V ⟶ C := Limits.pullback.fst i j
  let f : V ⟶ U := Limits.pullback.snd i j
  have comm : r ≫ i = f ≫ j := Limits.pullback.condition
  have lift' : f.LiftsFiniteFieldPoints (j ⁻¹' B) n := lift.pullback_snd j
  have liftA : f.LiftsFiniteFieldPoints A n := by
    intro E _ _ x hx
    apply lift' x
    exact fun t ht ↦ Or.inr ⟨t, hx ht, rfl⟩
  obtain ⟨E, fE, hE, x, _, hx, -, -⟩ := hrep 1
  obtain ⟨F, fF, hF, _, y, -, -⟩ := liftA x hx
  let L := SeparableClosure F
  let w := ξ F L ≫ y
  have : Nonempty V := ⟨w (IsLocalRing.closedPoint L)⟩
  have : IsIntegral C := hc.toIsVariety.toIsIntegral
  have : IsOpenImmersion r := inferInstanceAs (IsOpenImmersion (Limits.pullback.fst i j))
  have : IsIntegral V := isIntegral_of_isOpenImmersion r
  have : IsLocallyNoetherian C := LocallyOfFiniteType.isLocallyNoetherian q
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 _
  have : IsNormalIntegral C := Smooth.isNormalIntegral_of_isIntegral q
  have : SmoothOfRelativeDimension 1 (r ≫ q) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (r ≫ q))
  let s := (nonempty_fiber_iso (w ≫ f) z).some
  let β := pullbackQuotient δ f w s
  obtain ⟨φ₀, hc₀, value⟩ := interpolatesOn_curve p q i χ (w ≫ r)
  let φ : π₁ᵉᵗ(w ≫ r) →ₜ* M := ⟨φ₀, hc₀⟩
  let ψ := φ.comp (fundamentalGroupHom r w)
  have value' {D : Type u} [Field D] [Finite D] {t : Spec (.of D) ⟶ V} {a : π₁ᵉᵗ(w)}
      (ha : IsFieldFrobenius w t a) :
      (ψ a).toAdd = χ (ChowZero.fieldPoint p ((t ≫ f) ≫ j)) := by
    change (φ₀ (fundamentalGroupHom r w a)).toAdd = _
    rw [value (ha.map r), Category.assoc, comm, Category.assoc]
  refine ⟨π₁ᵉᵗ(w), inferInstance, inferInstance, inferInstance, β, ψ, n, hn, cop,
    hrep.surjective (cop.of_dvd_right (dvd_mul_right _ _)) liftA w s, ?_, ?_, ?_⟩
  · apply (dense_fieldFrobeniusElements_curve (r ≫ q) w).mono
    rintro a ⟨D, fD, hD', t, ht⟩
    exact ⟨D, fD, hD', t ≫ f, _, (ht.map f).conjAut z s, rfl, (value' ht).symm⟩
  · intro D _ _ t ht
    obtain ⟨R, _, _, _, u, hu, he⟩ := lift t (ht.trans Set.subset_union_left)
    obtain ⟨a, ha⟩ := exists_fieldFrobenius (w ≫ r) u
    obtain ⟨b, rfl⟩ := fundamentalGroupHom_surjective_of_isOpenImmersion r w a
    refine ⟨b, ?_⟩
    change (φ₀ (fundamentalGroupHom r w b)).toAdd = _
    rw [value ha, hu, ChowZero.fieldPoint_extension, he, map_nsmul]
  · intro D _ _ t a ha ht
    have ht' : Set.range t ⊆ j ⁻¹' B := by
      rintro _ ⟨v, rfl⟩
      exact Or.inl (ht (Set.mem_range_self v))
    obtain ⟨R, _, _, _, u, hu, he⟩ := lift' t ht'
    obtain ⟨b, hb⟩ := exists_fieldFrobenius w u
    refine ⟨b, ?_, ?_⟩
    · rw [← he]
      exact hb.isConj_pullbackQuotient δ f w s hu ha
    · rw [value' hb, hu, Category.assoc, ChowZero.fieldPoint_extension, he, map_nsmul]

end HigherDimensionalClassFieldTheory.Surfaces
