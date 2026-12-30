/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.ArithmeticClosedPoint
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import StacksCore.FieldTheory.AlgebraicClosure
import Mathlib.NumberTheory.NumberField.Units.Basic
import Mathlib.RingTheory.RingHom.EssFiniteType

/-! # Roots of unity at horizontal points of arithmetic schemes -/

public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

private theorem primitive_order_bound (K : Type u) [Field K] [CharZero K] [NumberField K]
    {ζ : K} {n : ℕ} (hn : 0 < n) (h : IsPrimitiveRoot ζ n) :
    n ≤ NumberField.Units.torsionOrder K := by
  let u : NumberField.RingOfIntegers K :=
    ⟨ζ, _root_.IsIntegral.of_pow hn (by rw [h.pow_eq_one]; exact isIntegral_one)⟩
  have hu : IsPrimitiveRoot u n := IsPrimitiveRoot.of_map_of_injective
    (f := algebraMap (NumberField.RingOfIntegers K) K)
    (show IsPrimitiveRoot (algebraMap (NumberField.RingOfIntegers K) K u) n from h)
    (IsFractionRing.injective _ _)
  have : NeZero n := ⟨hn.ne'⟩
  let v := hu.toRootsOfUnity.val
  have hv : v ∈ NumberField.Units.torsion K :=
    isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, hu.toRootsOfUnity.property⟩
  by_contra! hlt
  have he : u ^ NumberField.Units.torsionOrder K = 1 := by
    have hp := congrArg Units.val (NumberField.Units.pow_torsionOrder_eq_one K hv)
    rw [Units.val_pow_eq_pow_val] at hp
    exact hp
  exact hu.pow_ne_one_of_pos_of_lt (NumberField.Units.torsionOrder_ne_zero K) hlt he

theorem exists_root_bound_of_essFiniteType (F : Type u) [Field F] [CharZero F]
    [Algebra.EssFiniteType ℤ F] :
    ∃ N : ℕ, ∀ n > N, ¬ ∃ ζ : F, IsPrimitiveRoot ζ n := by
  have : Algebra.EssFiniteType ℚ F := Algebra.EssFiniteType.of_comp ℤ ℚ F
  let K := algebraicClosure ℚ F
  have : NumberField K := ⟨⟩
  refine ⟨NumberField.Units.torsionOrder K, ?_⟩
  rintro n hn ⟨ζ, hζ⟩
  have hn' := Nat.zero_le _ |>.trans_lt hn
  have ha : _root_.IsIntegral ℚ ζ :=
    _root_.IsIntegral.of_pow hn' (by rw [hζ.pow_eq_one]; exact isIntegral_one)
  let u : K := ⟨ζ, mem_algebraicClosure_iff'.mpr ha⟩
  have hu : IsPrimitiveRoot u n := IsPrimitiveRoot.of_map_of_injective
    (f := K.val) (show IsPrimitiveRoot (K.val u) n from hζ) K.val.injective
  exact hn.not_ge (primitive_order_bound K hn' hu)

/-- The order bound is uniform in the finite extension of the
function field used to test ramification at this particular point. -/
theorem Scheme.Hom.arithmetic_residue_root_bound {X : Scheme.{u}}
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p]
    (x : X) [CharZero (X.residueField x)] :
    ∃ N : ℕ, ∀ n > N, ¬ ∃ ζ : X.residueField x, IsPrimitiveRoot ζ n := by
  let R := ULift.{u} ℤ
  have hz : RingHom.FiniteType (algebraMap ℤ R) :=
    RingHom.FiniteType.of_surjective _ (fun y ↦ ⟨y.down, by
        apply ULift.ext
        simp only [algebraMap_int_eq, eq_intCast, ULift.down_intCast, Int.cast_eq, R]⟩)
  have : (p x).asIdeal.IsPrime := (p x).isPrime
  have h₀ : (algebraMap R (Localization.AtPrime (p x).asIdeal)).EssFiniteType :=
    RingHom.essFiniteType_algebraMap.mpr
      (Algebra.EssFiniteType.of_isLocalization _ (p x).asIdeal.primeCompl)
  have h₁ := (RingHom.FiniteType.of_surjective (Spec.stalkIso (.of R) (p x)).inv.hom
    (asIso (Spec.stalkIso (.of R) (p x)).inv).commRingCatIsoToRingEquiv.surjective).essFiniteType
  have h₂ := LocallyOfFiniteType.stalkMap p x
  have h₃ := (RingHom.FiniteType.of_surjective (IsLocalRing.residue (X.presheaf.stalk x))
    IsLocalRing.residue_surjective).essFiniteType
  have h := (((hz.essFiniteType.comp h₀).comp h₁).comp h₂).comp h₃
  have : Algebra.EssFiniteType ℤ (X.residueField x) :=
    RingHom.essFiniteType_algebraMap.mp (by convert! h using 1; exact Subsingleton.elim _ _)
  exact exists_root_bound_of_essFiniteType _

end AlgebraicGeometry
