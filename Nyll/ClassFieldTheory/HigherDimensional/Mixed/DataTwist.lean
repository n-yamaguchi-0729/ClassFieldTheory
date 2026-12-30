/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataDeck
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataPullback
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.TwistSpecialization
import Mathlib.Algebra.Field.ULift
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # A twisted splitting test at a regular fixed point -/

public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale CategoryTheory.PreGaloisCategory

local notation "ξ₀" F:max => Spec.algebraMap F (SeparableClosure F)

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable {p} {D : SplittingRule X} {Y T : Scheme.{u}}
    {L Ω : Type u} [Field L] [IsSepClosed L] [Field Ω] [IsSepClosed Ω]

open SemilinearDescent ProCGroups.Abelian ProCGroups.ProC.OpenNormalSubgroup

namespace IsCoveringDatum

variable (h : IsCoveringDatum p D) [IsIntegral X]

include h in
/-- An abelian character computing splitting on the open computes it
everywhere, even if the datum itself is nonabelian. -/
theorem splitting_of_character (hX : IsRegular X) (U : X.Opens) (hu : genericPoint X ∈ U)
    (z : Spec (.of Ω) ⟶ X) {B : Type v} [AddCommGroup B] [TopologicalSpace B]
    [DiscreteTopology B] (ψ : Additive (TopologicalAbelianization π₁ᵉᵗ(z)) →+ B)
    (hc : Continuous ψ)
    (he : ∀ {F : Type u} [Field F] [Finite F] (x : Spec (.of F) ⟶ X), Set.range x ⊆ U →
      (D.splits x ↔ ψ (Additive.ofMul (fieldPointFrobenius z x)) = 0))
    {E : Type u} [Field E] [Finite E] (v : Spec (.of E) ⟶ X) :
    D.splits v ↔ ψ (Additive.ofMul (fieldPointFrobenius z v)) = 0 := by
  let b : TopologicalAbelianization π₁ᵉᵗ(z) →ₜ* Multiplicative B :=
    ⟨ψ.toMultiplicativeRight, hc⟩
  let χ := b.comp (TopologicalAbelianization.mkₜ _)
  have hh : D.Fits (ker χ) := by
    apply h.fits_of_open hX U hu
    intro K _ _ x a hx ha
    change ψ (Additive.ofMul (TopologicalAbelianization.mk _ a)) = 0 ↔ D.splits x
    rw [ha.abelian, he x hx]
  obtain ⟨g, hg⟩ := exists_fieldFrobenius z v
  rw [← hg.abelian]
  exact (hh v hg).symm

variable [IsAffine X] [IsAffine Y] (j : Y ⟶ X) [LocallyOfFiniteType j] [IsDominant j]
    (hY : IsRegular Y) {U : X.Opens} (hu : genericPoint X ∈ U)
    {s : Y ⟶ Y} {m : ℕ} (he : DeckTest D U j s m)

include h hY hu he in
/-- The free twist transports the test for σ to a character valued
in the cyclic group of order m, taking the value 1 at its marked point. -/
theorem splits_of_freeTwist {E : Type u} [Field E] [Fintype E] {F : Type u}
    [Field F] [Finite F] [Algebra E F] {x : Spec (.of E) ⟶ Y} (R : FreeTwist F s x)
    (hj : s ≫ j = j) (ht : Module.finrank E F = m) :
    D.splits (x ≫ j) ↔ m ∣ 1 := by
  have := R.finiteType (j ≫ p)
  obtain ⟨i, hi, hx⟩ := R.exists_projection j hj
  obtain ⟨_, _⟩ := R.projection_properties p j i hi
  let z := Spec.algebraMap E (AlgebraicClosure E) ≫ R.c
  let : TopologicalSpace (ZMod m) := ⊥
  let : DiscreteTopology (ZMod m) := ⟨rfl⟩
  have hd (n : ℕ) : n • (1 : ZMod m) = 0 ↔ m ∣ n := by
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff]
  obtain ⟨ψ, hc, ht', hv⟩ := R.exists_character z j i hi (1 : ZMod m) ((hd _).mpr ht.symm.dvd)
  have hU : genericPoint _ ∈ i ⁻¹ᵁ U := by
    change i (genericPoint _) ∈ U
    rw [genericPoint_eq_of_isDominant]
    exact hu
  have hs := (h.pull (i ≫ p) i).splitting_of_character (R.regular hY) _ hU z ψ hc
    (fun {K} _ _ v hV => by
      let := Fintype.ofFinite K
      obtain ⟨n, a, ha, hf, hψ⟩ := hv v
      rw [hψ, hd, SplittingRule.pull_splits]
      refine he (v ≫ i) ?_ n a ha hf
      rintro _ ⟨b, rfl⟩
      exact hV (Set.mem_range_self b)) R.c
  rw [SplittingRule.pull_splits, hx, ht'] at hs
  exact hs.trans (by simpa only [one_smul] using hd 1)

include h hY hu he in
theorem splits_of_fixed_point [IsIntegral Y] (hm : 0 < m)
    (hs : End.of s ^ m = 1) (hj : s ≫ j = j)
    {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ Y) (hsx : x ≫ s = x) :
    D.splits (x ≫ j) ↔ m ∣ 1 := by
  let := Fintype.ofFinite E
  have : IsIso s := (CategoryTheory.isUnit_iff_isIso (End.of s)).mp (IsUnit.of_pow_eq_one hs hm.ne')
  have : NeZero m := ⟨hm.ne'⟩
  have : Fact (ringChar E).Prime := ⟨CharP.char_is_prime E _⟩
  let K := ULift.{u} (FiniteField.Extension E (ringChar E) m)
  have hK : Module.finrank E K = m := by
    unfold K
    rw [finrank_ulift, FiniteField.finrank_extension]
  obtain ⟨R⟩ := nonempty_freeTwist (L := K) s x hsx (hK.symm ▸ hs)
  exact h.splits_of_freeTwist j hY hu he R hj hK

end IsCoveringDatum

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
