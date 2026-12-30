/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Presentation
public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.PrincipalDensity
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.FinitePrime

/-! # The arithmetic divisor map and density of its image -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]

variable (U : Set (HeightOneSpectrum (𝓞 K)))

local notation "I" => IdeleGroup K
local notation "C" => IdeleClassGroup K
local notation "V" => HeightOneSpectrum (𝓞 K)

open IdeleGroup

variable (hU : Uᶜ.Finite)

/-- Evaluate a tuple of archimedean, boundary and divisor coordinates. -/
def fromCoordinates (hU : Uᶜ.Finite) : Coordinates K U →ₜ* Classes K U where
  toMonoidHom := (localEquiv K U hU).toMulEquiv.toMonoidHom.comp (QuotientGroup.mk' _)
  continuous_toFun := (localEquiv K U hU).continuous.comp QuotientGroup.continuous_mk

@[simp]
theorem fromCoordinates_apply (a : I) : fromCoordinates K U hU (coordinates K U a) =
    fromIdele K U a := localEquiv_mk K U hU a

/-- Inclusion of the direct sum on the interior points. -/
def divisorClass (hU : Uᶜ.Finite) : Divisors K U →* Classes K U where
  toFun d := fromCoordinates K U hU (1, 1, d)
  map_one' := map_one (fromCoordinates K U hU)
  map_mul' a b := by
    simpa only [Prod.mk_mul_mk, one_mul] using
      map_mul (fromCoordinates K U hU) (1, 1, a) (1, 1, b)

theorem divisorClass_dense : DenseRange (divisorClass K U hU) := by
  intro y
  obtain ⟨a, rfl⟩ := surjective_fromIdele K U y
  let c := coordinates K U a
  let f : InfiniteIdeleGroup K × Boundary K U → Classes K U :=
    fun b => fromCoordinates K U hU (b.1, b.2, c.2.2)
  have hc : Continuous f := (fromCoordinates K U hU).continuous.comp
    (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  rw [mem_closure_iff]
  intro S hS ha
  obtain ⟨b, hb⟩ := (dense_principal_boundary K U hU).exists_mem_open (hS.preimage hc)
    ⟨(c.1, c.2.1), show fromCoordinates K U hU (coordinates K U a) ∈ S by
      rwa [fromCoordinates_apply]⟩
  let t := coordinates K U (principalIdele K b)
  have ht : fromCoordinates K U hU t = 1 := by
    unfold t
    rw [fromCoordinates_apply]
    change fromIdeleClass K U (toStandardClass K (principalIdele K b)) = _
    rw [toStandardClass_principalIdele, map_one]
  refine ⟨f (t.1, t.2.1), hb, c.2.2 / t.2.2, ?_⟩
  change fromCoordinates K U hU (1, 1, c.2.2 / t.2.2) =
    fromCoordinates K U hU (t.1, t.2.1, c.2.2)
  have he : (1, 1, c.2.2 / t.2.2) = (t.1, t.2.1, c.2.2) / t :=
    Prod.ext (div_eq_one.mpr rfl).symm (Prod.ext (div_eq_one.mpr rfl).symm rfl)
  rw [he, map_div, ht, div_one]

/-- The positive generator at a prime has normalized order one. -/
def primeDivisor (v : U) : Divisors K U :=
  (divisorEquiv K U).symm (Multiplicative.ofAdd (Finsupp.single v 1))

theorem coordinates_finitePrimeIdele (v : U) :
    coordinates K U (finitePrimeIdele v.val) = (1, 1, primeDivisor K U v) := by
  classical
  rw [coordinates_apply, infinitePart_finitePrimeIdele]
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · funext w
    exact finitePlaceIdele_finiteComponent_of_ne _ _ _ (fun h => w.property (h.symm ▸ v.property))
  · apply (divisorEquiv K U).injective
    apply Multiplicative.toAdd.injective
    ext w
    change (divisorEquiv K U (divisor K U (finiteCoordinates (finitePrimeIdele v.val)))).toAdd w =
      (Finsupp.single v (1 : ℤ)) w
    rw [divisor_apply, ← finiteComponent_apply, finitePrimeIdele]
    by_cases he : w = v
    · subst w
      rw [finitePlaceIdele_finiteComponent_same,
        FiniteIdeleGroup.localOrder_chosenLocalOrderSection,
        Finsupp.single_eq_same]
    · rw [finitePlaceIdele_finiteComponent_of_ne _ _ _ (fun e => he (Subtype.ext e)),
        map_one, Finsupp.single_eq_of_ne he]
      rfl

theorem divisorClass_prime (v : U) :
    divisorClass K U hU (primeDivisor K U v) = fromIdele K U (finitePrimeIdele v.val) := by
  change fromCoordinates K U hU (1, 1, primeDivisor K U v) = _
  rw [← coordinates_finitePrimeIdele, fromCoordinates_apply]

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
