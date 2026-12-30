/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.GeometricSequence
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Pushforward
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianDomination
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianGeometricHom
public import Nyll.ProCGroups.Completion.AbstractOpenSubgroups

/-! # The norm criterion on the full geometric Wiesend group -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω L : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    [Field L] [IsSepClosed L] {X Y : Scheme.{u}}

/-- The image of the pushforward of the entire class group of a cover. -/
def normSubgroup (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [QuasiCompact p]
    [IsSeparated p] (W : FiniteEtale X) : AddSubgroup (Classes p) :=
  (push (W.hom ≫ p) p W.hom rfl).range

variable [IsIntegral X] [IsIntegral Y]
    {p : X ⟶ Spec (.of k)} [Smooth p] [QuasiCompact p] [IsSeparated p]
    {q : Y ⟶ Spec (.of k)} [Smooth q]
    {x : Spec (.of Ω) ⟶ X} {y : Spec (.of L) ⟶ Y}
    (hp : GeometricSequence p x) (hq : GeometricSequence q y)
    (f : Y ⟶ X) [IsFinite f] (hf : f ≫ p = q)

local notation "πab" => abelianFundamentalGroupHom y f x
local notation "G" => TopologicalAbelianization π₁ᵉᵗ(x)

include hp hq in
/-- Integral degree lifts along a morphism over the base field. Thus
membership in the norm group can be tested on the abelianized groups. -/
theorem GeometricSequence.mem_norm_iff (a : Classes p) :
    a ∈ (push q p f hf).range ↔
      (reciprocity p x a).toMul ∈ (πab).toMonoidHom.range := by
  constructor
  · rintro ⟨b, rfl⟩
    exact ⟨(reciprocity q y b).toMul, reciprocity_push q p f hf y x b⟩
  · rintro ⟨g, hg⟩
    change πab g = (reciprocity p x a).toMul at hg
    have hu : degreeObstruction q y (Additive.ofMul g) = 0 := by
      change ClassFormation.degreeModInt (profiniteDegree q y g).toAdd = 0
      rw [ClassFormation.degreeModInt_eq_zero_iff]
      refine ⟨degree p a, Eq.symm ((profiniteDegree_eq_intCast q y g _).mpr ?_)⟩
      rw [← abelianArithmetic_map q y p x f hf, hg]
      exact (profiniteDegree_eq_intCast p x _ _).mp (profiniteDegree_reciprocity p x a)
    obtain ⟨b, hb⟩ := (hq.exact _).mp hu
    refine ⟨b, hp.injective (Additive.toMul.injective ?_)⟩
    rw [← reciprocity_push q p f hf y x b, hb]
    exact hg

include hp hq hf in
/-- A finite étale norm subgroup is pulled back from an open subgroup. -/
theorem GeometricSequence.norm_preimage [IsFiniteEtale f] :
    let U : OpenSubgroup G := ⟨(πab).toMonoidHom.range,
      isOpen_abelianFundamentalGroupHom_range x f y⟩
    (push q p f hf).range = (openPreimage (reciprocity p x) U).val := by
  intro U
  ext a
  rw [mem_openPreimage]
  exact hp.mem_norm_iff hq f hf a

include hp hq hf in
theorem GeometricSequence.norm_open_finite [IsFiniteEtale f] :
    IsOpen ((push q p f hf).range : Set (Classes p)) ∧
      Finite (Classes p ⧸ (push q p f hf).range) := by
  let U : OpenSubgroup G := ⟨(πab).toMonoidHom.range,
    isOpen_abelianFundamentalGroupHom_range x f y⟩
  rw [hp.norm_preimage hq f hf]
  refine ⟨?_, (openPreimage (reciprocity p x) U).property⟩
  have he : ((openPreimage (reciprocity p x) U).val : Set (Classes p)) =
      (fun a ↦ (reciprocity p x a).toMul) ⁻¹' (U : Set G) :=
    Set.ext (mem_openPreimage _ U)
  rw [he]
  exact U.isOpen.preimage (continuous_toMul.comp (continuous_reciprocity p x))

local notation "R" => MonoidHom.range (ContinuousMonoidHom.toMonoidHom πab)
local notation "N₀" => AddMonoidHom.range (push q p f hf)

include hp hq hf in
/-- The actual reciprocity map identifies the quotient by norms with the
abelian cokernel, also when the given cover is not Galois. -/
theorem GeometricSequence.norm_quotient [IsFiniteEtale f] :
    ∃ e : (Classes p ⧸ N₀) ≃+ Additive (G ⧸ R), ∀ a,
      e (QuotientAddGroup.mk' N₀ a) =
        Additive.ofMul (QuotientGroup.mk' R (reciprocity p x a).toMul) := by
  have := (hp.norm_open_finite hq f hf).2
  have : IsClosed (R : Set G) := (isCompact_range (πab).continuous).isClosed
  have he : N₀ = ((QuotientGroup.mk' R).toAdditive.comp (reciprocity p x)).ker := by
    ext a
    rw [hp.mem_norm_iff hq f hf]
    exact (QuotientGroup.eq_one_iff (N := R) (reciprocity p x a).toMul).symm
  exact ⟨quotientEquivOfDense (reciprocity p x) (dense_reciprocity p x) N₀ R he,
    quotientEquivOfDense_mk _ _ _ _ he⟩

include hp hq hf in
theorem GeometricSequence.norm_index_dvd_finrank [IsFiniteEtale f] :
    Nat.card (Classes p ⧸ N₀) ∣ f.finrank ((y ≫ f) (IsLocalRing.closedPoint L)) := by
  obtain ⟨e, _⟩ := hp.norm_quotient hq f hf
  rw [Nat.card_congr (e.toEquiv.trans Additive.toMul), ← Subgroup.index_eq_card]
  exact abelianFundamentalGroupHom_index_dvd_finrank y f x

end HigherDimensionalClassFieldTheory.Wiesend
