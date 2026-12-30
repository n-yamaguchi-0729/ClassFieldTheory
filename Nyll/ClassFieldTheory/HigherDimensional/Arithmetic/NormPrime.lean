/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Arithmetic.Norm
public import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Idele.FinitePrime

/-! # Norms and the residue-degree multiplicity on arithmetic closed points -/

@[expose] public section

noncomputable section

universe u

open scoped NumberField
open IsDedekindDomain Topology

namespace HigherDimensionalClassFieldTheory.Wiesend.Arithmetic

variable (K : Type u) [Field K] [NumberField K]
variable (L : Type u) [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
    (U : Set (HeightOneSpectrum (𝓞 K))) (V : Set (HeightOneSpectrum (𝓞 L)))
    (h : ∀ w ∈ V, finitePlaceBelow (K := K) w ∈ U)

open IdeleGroup

local notation "C" => Classes K U
local notation "B" => Classes L V

theorem fromIdele_unit (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ U)
    (x : (v.adicCompletion K)ˣ) (hx : (FiniteIdeleGroup.localOrder v x).toAdd = 0) :
    fromIdele K U (finitePlaceIdele v x) = 1 := by
  change finitePlaceIdele v x ∈ (fromIdele K U).toMonoidHom.ker
  rw [fromIdele_ker]
  refine (le_sup_left : interiorUnits K U ≤ interiorUnits K U ⊔ principalSubgroup K) ?_
  rw [mem_interiorUnits]
  refine ⟨infinitePart_finitePlaceIdele _ _, ?_, ?_⟩
  · intro w
    apply (FiniteIdeleGroup.localOrder_eq_zero_iff w
      (finiteComponent w (finitePlaceIdele v x))).mp
    by_cases e : w = v
    · subst w
      rwa [finitePlaceIdele_finiteComponent_same]
    · rw [finitePlaceIdele_finiteComponent_of_ne _ _ _ e, map_one]
      rfl
  · intro w hw
    exact finitePlaceIdele_finiteComponent_of_ne _ _ _ (fun e => hw (e.symm ▸ hv))

/-- Every element of an interior completion contributes only its order. -/
theorem fromIdele_finitePlace (v : HeightOneSpectrum (𝓞 K)) (hv : v ∈ U)
    (x : (v.adicCompletion K)ˣ) :
    fromIdele K U (finitePlaceIdele v x) =
      fromIdele K U (finitePrimeIdele v) ^ (FiniteIdeleGroup.localOrder v x).toAdd := by
  let a := FiniteIdeleGroup.chosenLocalOrderSection v 1
  let n := (FiniteIdeleGroup.localOrder v x).toAdd
  have ha : FiniteIdeleGroup.localOrder v a = Multiplicative.ofAdd (1 : ℤ) :=
    Multiplicative.toAdd.injective (FiniteIdeleGroup.localOrder_chosenLocalOrderSection v 1)
  have ht : (FiniteIdeleGroup.localOrder v (x / a ^ n)).toAdd = 0 := by
    rw [map_div, map_zpow, ha]
    change n - n • (1 : ℤ) = 0
    simp only [Int.zsmul_eq_mul, mul_one, sub_self]
  have h₁ := fromIdele_unit K U v hv _ ht
  rw [map_div, map_zpow, map_div, map_zpow, div_eq_one] at h₁
  exact h₁

include h in
/-- Push a closed point through a finite field extension, with precisely
the inertia degree and with no ramification-index multiplier. -/
theorem classNorm_prime (w : HeightOneSpectrum (𝓞 L)) (hw : w ∈ V) :
    classNorm K L U V h (fromIdele L V (finitePrimeIdele w)) =
      fromIdele K U (finitePrimeIdele (finitePlaceBelow (K := K) w)) ^
        w.asIdeal.inertiaDeg (𝓞 K) := by
  let v := finitePlaceBelow (K := K) w
  let W : {w : HeightOneSpectrum (𝓞 L) // finitePlaceBelow (K := K) w = v} := ⟨w, rfl⟩
  let a := FiniteIdeleGroup.chosenLocalOrderSection w 1
  have ht := norm_finitePlaceIdele_eq_finitePlaceIdele_normUnits v W a
  rw [classNorm_fromIdele]
  change fromIdele K U (IdeleGroup.norm K L (finitePlaceIdele W.val a)) = _
  rw [ht,
    fromIdele_finitePlace K U v (h w hw), FiniteIdeleGroup.localOrder_normUnits K L v W a,
    FiniteIdeleGroup.localOrder_chosenLocalOrderSection, mul_one, zpow_natCast]

end HigherDimensionalClassFieldTheory.Wiesend.Arithmetic
