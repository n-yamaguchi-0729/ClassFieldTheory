/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.Powers
public import Nyll.EtaleFundamentalGroups.GaloisCategories.FiberIso
public import Nyll.ProCGroups.FiniteGroups.ConjugacyClasses
public import Nyll.SchemeTheory.Morphisms.FiniteFieldLift

/-! # Detecting a finite quotient by finitely many Frobenius classes -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]
    {Ω L : Type u} [Field Ω] [IsSepClosed Ω] [Field L] [IsSepClosed L]
    {z : Spec (.of Ω) ⟶ X} {G : Type v} [Group G] [TopologicalSpace G]
    (δ : π₁ᵉᵗ(z) →ₜ* G)

/-- Every element of the quotient occurs at a point supported in the given set. -/
def HasFrobeniusRepresentatives (S : Set X) : Prop :=
  ∀ g : G, ∃ (E : Type u) (_ : Field E) (_ : Finite E) (x : Spec (.of E) ⟶ X)
    (a : π₁ᵉᵗ(z)), Set.range x ⊆ S ∧ IsFieldFrobenius z x a ∧ δ a = g

/-- Density gives a simultaneous set of representatives with finite support. -/
theorem exists_finite_frobenius_representatives [Finite G] [DiscreteTopology G]
    (hd : Dense (fieldFrobeniusElements z)) (hs : Function.Surjective δ) :
    ∃ S : Set X, S.Finite ∧ HasFrobeniusRepresentatives δ S := by
  have ht (g : G) : ∃ T : Set X, T.Finite ∧
      ∃ (E : Type u) (_ : Field E) (_ : Finite E) (x : Spec (.of E) ⟶ X)
        (a : π₁ᵉᵗ(z)), Set.range x ⊆ T ∧ IsFieldFrobenius z x a ∧ δ a = g := by
    obtain ⟨a, ha⟩ := hs g
    obtain ⟨b, ⟨E, fld, fin, x, hb⟩, he⟩ :=
      hd.exists_mem_open ((isOpen_discrete {g}).preimage δ.continuous) ⟨a, ha⟩
    exact ⟨Set.range x, Set.finite_range x, E, fld, fin, x, b, Set.Subset.rfl, hb, he⟩
  choose T hT h using ht
  refine ⟨⋃ g, T g, Set.finite_iUnion hT, fun g ↦ ?_⟩
  obtain ⟨E, fld, fin, x, a, hx, ha, he⟩ := h g
  exact ⟨E, fld, fin, x, a, hx.trans (Set.subset_iUnion T g), ha, he⟩

variable {δ} {S : Set X}

/-- Transport a finite quotient to the source of a morphism along a chosen path. -/
def pullbackQuotient (δ : π₁ᵉᵗ(z) →ₜ* G) (f : Y ⟶ X) (w : Spec (.of L) ⟶ Y)
    (s : fiber (w ≫ f) ≅ fiber z) : π₁ᵉᵗ(w) →ₜ* G :=
  δ.comp (ContinuousMonoidHom.comp
    (⟨s.conjAut.toMonoidHom, continuous_conjAut s⟩ : π₁ᵉᵗ(w ≫ f) →ₜ* π₁ᵉᵗ(z))
    (fundamentalGroupHom f w))

/-- The Frobenius at a lift of a marked point maps to the corresponding power,
up to conjugation. -/
theorem IsFieldFrobenius.isConj_pullbackQuotient (δ : π₁ᵉᵗ(z) →ₜ* G)
    (f : Y ⟶ X) (w : Spec (.of L) ⟶ Y) (s : fiber (w ≫ f) ≅ fiber z)
    {E F : Type u} [Field E] [Finite E] [Field F] [Finite F] [Algebra E F]
    {x : Spec (.of E) ⟶ X} {y : Spec (.of F) ⟶ Y} (hy : y ≫ f = ξ E F ≫ x)
    {a : π₁ᵉᵗ(z)} {b : π₁ᵉᵗ(w)} (hb : IsFieldFrobenius w y b)
    (ha : IsFieldFrobenius z x a) :
    IsConj (δ a ^ Module.finrank E F) (pullbackQuotient δ f w s b) := by
  have hl := (hb.map f).conjAut z s
  rw [hy] at hl
  obtain ⟨c, hc⟩ := (ha.extension F).conjugate hl
  apply isConj_iff.mpr
  refine ⟨δ c, ?_⟩
  change _ = δ (s.conjAut (fundamentalGroupHom f w b))
  rw [hc, map_mul, map_mul, map_inv, map_pow]

/-- A lift of the marked points of degree prime to the order of the quotient
still sees the whole quotient, regardless of the paths used at the lifts. -/
theorem HasFrobeniusRepresentatives.surjective [Finite G]
    (h : HasFrobeniusRepresentatives δ S) {n : ℕ} (hn : n.Coprime (Nat.card G))
    {f : Y ⟶ X} (hf : f.LiftsFiniteFieldPoints S n) (w : Spec (.of L) ⟶ Y)
    (s : fiber (w ≫ f) ≅ fiber z) :
    Function.Surjective (pullbackQuotient δ f w s) := by
  apply (MonoidHom.range_eq_top (f := (pullbackQuotient δ f w s).toMonoidHom)).mp
  apply Subgroup.eq_top_of_forall_isConj
  intro g
  obtain ⟨d, rfl⟩ := hn.symm.pow_left_bijective.surjective g
  obtain ⟨E, fld, fin, x, a, hx, ha, rfl⟩ := h d
  obtain ⟨F, fld', fin', alg, y, hy, he⟩ := hf x hx
  obtain ⟨b, hb⟩ := exists_fieldFrobenius w y
  have hc := hb.isConj_pullbackQuotient δ f w s hy ha
  rw [he] at hc
  exact ⟨_, ⟨b, rfl⟩, hc.symm⟩

end AlgebraicGeometry.FiniteEtale
