/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DeckLabels
public import Nyll.EtaleFundamentalGroups.Arithmetic.TwistCharacter
public import Nyll.SchemeTheory.Descent.RegularTwist
import Mathlib.Algebra.Field.ULift
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Mixed specialization of Frobenius values at a fixed point -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open SemilinearDescent AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [IsIntegral X] [IsAffine X] [IsIntegral Y] [IsAffine Y]
    (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] [IsDominant p]
    {T : Type v} [AddCommGroup T] [TopologicalSpace T] [DiscreteTopology T]
    (φ : Classes p →+ T) (hφ : Continuous φ) (j : Y ⟶ X) [LocallyOfFiniteType j] [IsDominant j]
    (hY : IsRegular Y) (U : X.Opens) (hu : genericPoint X ∈ U)
    {s : Y ⟶ Y} (t : T) (he : LiftValues p φ U j s t)

include hφ hY hu he

omit [IsIntegral Y] in
/-- The full class group on the regular quotient carries both the
given character and the deck character. Agreement on a dense open
forces agreement at the prescribed point. -/
theorem value_of_freeTwist {E L : Type u} [Field E] [Fintype E] [Field L] [Finite L]
    [Algebra E L] {x : Spec (.of E) ⟶ Y} (D : FreeTwist L s x) (hj : s ≫ j = j)
    (ht : Module.finrank E L • t = 0) : φ (fieldClass p (x ≫ j)) = t := by
  have := D.finiteType (j ≫ p)
  obtain ⟨i, hi, hx⟩ := D.exists_projection j hj
  obtain ⟨_, _⟩ := D.projection_properties p j i hi
  let z := Spec.algebraMap E (AlgebraicClosure E) ≫ D.c
  obtain ⟨ψ, hc, ht', hv⟩ := D.exists_character z j i hi t ht
  have hr := ((i ≫ p).arithmetic_regular_iff).mp (D.regular hY)
  have h : Matches p φ i ψ := by
    apply matches_of_open p φ hφ (i ≫ p) i hr ψ hc (i ⁻¹ᵁ U)
    · exact (show i (genericPoint _) ∈ U by rw [genericPoint_eq_of_isDominant]; exact hu)
    intro K _ _ v hV
    let := Fintype.ofFinite K
    obtain ⟨n, a, ha, hf, hψ⟩ := hv v
    refine hψ.trans (he (v ≫ i) ?_ n a ha hf).symm
    rintro _ ⟨b, rfl⟩
    exact hV (Set.mem_range_self b)
  rw [← hx, ← h, ht']

/-- The label at any finite fixed point is determined by the Frobenius
test over the dense open, even when the fixed point lies on the boundary. -/
theorem value_of_fixed_point (n : ℕ) (hn : 0 < n)
    (hs : End.of s ^ n = 1) (hj : s ≫ j = j) (ht : n • t = 0)
    {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ Y) (hsx : x ≫ s = x) :
    φ (fieldClass p (x ≫ j)) = t := by
  let := Fintype.ofFinite E
  have : IsIso s := (CategoryTheory.isUnit_iff_isIso (End.of s)).mp (IsUnit.of_pow_eq_one hs hn.ne')
  have : NeZero n := ⟨hn.ne'⟩
  have : Fact (ringChar E).Prime := ⟨CharP.char_is_prime E _⟩
  let L := ULift.{u} (FiniteField.Extension E (ringChar E) n)
  have hL : Module.finrank E L = n := by
    unfold L
    rw [finrank_ulift, FiniteField.finrank_extension]
  obtain ⟨D⟩ := nonempty_freeTwist (L := L) s x hsx (hL.symm ▸ hs)
  exact value_of_freeTwist p φ hφ j hY U hu t he D hj (hL.symm ▸ ht)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
