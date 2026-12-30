/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.IntegerOpen
public import Nyll.SchemeTheory.Normalization.Normal
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! # Totally imaginary constants on horizontal curves

On a normal integral scheme each algebraic integer in the function field
is regular at every point. At a point with a characteristic-zero residue
field the nonzero rational integers are units, so the entire number field
of constants specializes. This applies to the generic point of each
horizontal arithmetic curve, without assuming dominance over the scheme.
-/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry
open scoped NumberField nonZeroDivisors

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X : Scheme.{u}} [IsIntegral X] [IsNormal X]
    {F : Type v} [Field F] [NumberField F] (e : F →+* X.functionField)

omit [NumberField F] in
/-- Algebraic integers embedded in the function field lift uniquely to every local ring. -/
theorem existsUnique_stalkIntegerConstants (x : X) :
    ∃! g : 𝓞 F →+* X.presheaf.stalk x,
      ∀ a : 𝓞 F, algebraMap (X.presheaf.stalk x) X.functionField (g a) = e (a : F) := by
  let A := X.presheaf.stalk x
  have : IsIntegrallyClosed A := IsNormal.stalk_normal x
  have hi (a : 𝓞 F) : ∃ b : A, algebraMap A X.functionField b = e (a : F) :=
    IsIntegrallyClosed.algebraMap_eq_of_integral (map_isIntegral_int e a.property).tower_top
  choose g hg using hi
  have hinj := IsFractionRing.injective A X.functionField
  let φ : 𝓞 F →+* A :=
    { toFun := g
      map_one' := hinj (by rw [hg, map_one]; exact map_one e)
      map_mul' a b := hinj (by rw [hg, map_mul, hg, hg]; exact map_mul e _ _)
      map_zero' := hinj (by rw [hg, map_zero]; exact map_zero e)
      map_add' a b := hinj (by rw [hg, map_add, hg, hg]; exact map_add e _ _) }
  exact ⟨φ, hg, fun ψ hψ => RingHom.ext fun a => hinj ((hψ a).trans (hg a).symm)⟩

/-- A local map to a characteristic-zero field makes all rational denominators
invertible, so the number field itself is contained in the local ring. -/
theorem existsUnique_stalkFieldConstants (x : X) {K : Type w} [Field K] [CharZero K]
    (p : X.presheaf.stalk x →+* K) [IsLocalHom p] :
    ∃! g : F →+* X.presheaf.stalk x,
      (algebraMap (X.presheaf.stalk x) X.functionField).comp g = e := by
  obtain ⟨g, hg, _⟩ := existsUnique_stalkIntegerConstants e x
  have hu : ∀ a : Algebra.algebraMapSubmonoid (𝓞 F) ℤ⁰, IsUnit (g a.val) := by
    rintro ⟨_, n, hn, rfl⟩
    apply isUnit_of_map_unit p
    change IsUnit (p (g (algebraMap ℤ (𝓞 F) n)))
    rw [algebraMap_int_eq, eq_intCast, map_intCast, map_intCast, isUnit_iff_ne_zero]
    exact Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hn)
  let φ : F →+* X.presheaf.stalk x := IsLocalization.lift hu
  have hφ : (algebraMap (X.presheaf.stalk x) X.functionField).comp φ = e := by
    apply IsFractionRing.ringHom_ext (A := 𝓞 F)
    intro a
    rw [RingHom.comp_apply, show φ (algebraMap (𝓞 F) F a) = g a from IsLocalization.lift_eq hu a]
    exact hg a
  refine ⟨φ, hφ, fun ψ hψ => RingHom.ext fun a => ?_⟩
  apply IsFractionRing.injective (X.presheaf.stalk x) X.functionField
  exact DFunLike.congr_fun (hψ.trans hφ.symm) a

include e in
/-- Specialization into any characteristic-zero field-valued point. -/
theorem exists_fieldEmbedding_of_point {K : Type u} [Field K] [CharZero K]
    (p : Spec (.of K) ⟶ X) : Nonempty (F →+* K) := by
  obtain ⟨g, _, _⟩ := existsUnique_stalkFieldConstants e _ (Scheme.stalkClosedPointTo p).hom
  exact ⟨(Scheme.stalkClosedPointTo p).hom.comp g⟩

variable [NumberField.IsTotallyComplex F]

include e in
/-- Every characteristic-zero field-valued point contains a totally imaginary field. -/
theorem isTotallyComplex_of_point {K : Type u} [Field K] [CharZero K]
    (p : Spec (.of K) ⟶ X) : NumberField.IsTotallyComplex K := by
  obtain ⟨g⟩ := exists_fieldEmbedding_of_point e p
  let := g.toAlgebra
  exact NumberField.isTotallyComplex_of_algebra F K

include e in
/-- In particular the number field of every horizontal curve is totally imaginary. -/
theorem isTotallyComplex_of_curve {T : Scheme.{u}} [IsIntegral T] (f : T ⟶ X)
    (K : Type u) [Field K] [NumberField K]
    (j : T ⟶ Spec (.of (𝓞 K))) [IsOpenImmersion j] :
    NumberField.IsTotallyComplex K :=
  isTotallyComplex_of_point e (Arithmetic.genericSource K j ≫ f)

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
