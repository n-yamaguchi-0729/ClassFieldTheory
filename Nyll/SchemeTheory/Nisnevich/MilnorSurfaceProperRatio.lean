/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceProperShift
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceIncidentPrime

/-! # Simultaneous avoidance of the components of a germ

A generically principal function invertible on the components of an
integral germ admits a representative whose two terms avoid all those
components. The resulting ratio intersects the germ properly.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace Order Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor RingMilnor.Surface

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] (I : X.IdealSheafData)

section Ratio

variable (x : X)

local notation "F" => X.functionField
local notation "R" => X.presheaf.stalk x
local notation "ι" => algebraMap (R) (F)

theorem exists_stalk_ratio_avoiding (hX : HasCommonAffine X) (hf : (boundaryGenerics I).Finite)
    {b : R} (hb : b ≠ 0) (hb' : ¬ IsUnit b) {u : X.functionFieldˣ}
    (hu : GenericallyPrincipal I u)
    (hp : ∀ p : HeightOnePrime (R), b ∈ p.val.asIdeal →
      u ∈ principalAt I (pointOfHeightOnePrime p)) :
    ∃ (a₀ n : R) (a : X.functionFieldˣ), GenericallyRegular I a ∧
      (a : F) = ι a₀ ∧ (u : F) * a = ι (a₀ + n) ∧ n ∈ I.stalkIdeal x ∧
      ∀ p : HeightOnePrime (R), b ∈ p.val.asIdeal → a₀ * (a₀ + n) ∉ p.val.asIdeal := by
  let T := {p : HeightOnePrime (R) | b ∈ p.val.asIdeal}
  have hT : T.Finite := finite_heightOnePrime_mem (mem_nonZeroDivisors_iff_ne_zero.mpr hb)
  let s := (pointOfHeightOnePrime '' T) ∪ boundaryGenerics I
  have hs : s.Finite := (hT.image _).union hf
  obtain ⟨p, hp'⟩ := exists_heightOne_mem hb hb'
  have hne : s.Nonempty := ⟨pointOfHeightOnePrime p, Or.inl ⟨p, hp', rfl⟩⟩
  obtain ⟨U, hU, hmem⟩ := hX _ (hs.insert x)
  have hx := hmem (Set.mem_insert x _)
  let : Nonempty U := ⟨⟨_, hx⟩⟩
  have hsU : s ⊆ U := (Set.subset_insert _ _).trans hmem
  have h (y : X) (hy : y ∈ s) : u ∈ principalAt I y := by
    rcases hy with ⟨q, hq, rfl⟩ | hq
    · exact hp q hq
    · exact hu _ hq.1 hq.2
  obtain ⟨A, D, hI, e, hA, hD⟩ := exists_common_ratio hU s hs hsU I u hne h
  let f := X.presheaf.germ U x hx
  have hd : f D ∉ p.val.asIdeal := germ_notMem_prime x p hx (hD (Or.inl ⟨p, hp', rfl⟩))
  have hd' : f D ≠ 0 := fun he => hd (he ▸ Ideal.zero_mem _)
  let a := Puncture.genericUnit x hd'
  have ea : (a : F) = X.germToFunctionField U D := X.algebraMap_germ_eq_germToFunctionField hx D
  refine ⟨f D, f (A - D), a, ?_, rfl, ?_, I.germ_mem_stalkIdeal ⟨U, hU⟩ hx hI, ?_⟩
  · intro η hη hn
    exact regularUnits_of_section ea (hD (Or.inr ⟨hη, hn⟩))
  · rw [ea, e, map_sub, add_sub_cancel]
    exact (X.algebraMap_germ_eq_germToFunctionField hx A).symm
  · intro q hq
    have hqs : pointOfHeightOnePrime q ∈ s := Or.inl ⟨q, hq, rfl⟩
    rw [map_sub, add_sub_cancel]
    exact q.val.isPrime.mul_notMem (germ_notMem_prime x q hx (hD hqs))
      (germ_notMem_prime x q hx (hA hqs))

end Ratio

variable [IsNormal X] [JacobsonSpace X] {A : Type v} [AddCommGroup A]
    (χ : SurfaceCharacters I A) (hχ : HasSurfaceModulus I χ) (hX : HasCommonAffine X)
    (hd : ∀ x : Boundary I, coheight x.val.val = 2)
    (hr : ∀ u v, ∑ᶠ x, surfaceCharacter I χ x (fieldPair u v) = 0)
    (hf : (boundaryGenerics I).Finite) (x : Boundary I)

local notation "R" => X.presheaf.stalk x.val.val

include hχ hX hd hr hf in
theorem surfaceCharacter_proper_germ {u b : X.functionFieldˣ}
    (hu : GenericallyPrincipal I u) (hb : GenericallyRegular I b)
    {b₀ : R} (eb : (b : X.functionField) = algebraMap (R) X.functionField b₀)
    (hp : ∀ p : HeightOnePrime (R), b₀ ∈ p.val.asIdeal →
      u ∈ regularUnits (pointOfHeightOnePrime p)) :
    surfaceCharacter I χ x (fieldPair u b) = 0 := by
  by_cases hu' : IsUnit b₀
  · exact surfaceCharacter_regularUnits I χ hχ hX hd hr x hu
      ((regularUnits_of_germ _ eb).mpr hu')
  have hb₀ : b₀ ≠ 0 := fun h => b.ne_zero (by rw [eb, h, map_zero])
  have hq (p : HeightOnePrime (R)) (h : b₀ ∈ p.val.asIdeal) :
      u ∈ principalAt I (pointOfHeightOnePrime p) := by
    by_cases he : pointOfHeightOnePrime p ∈ I.support
    · exact hu _ he (prime_not_closed x.val.val (hd x) p)
    unfold principalAt
    rw [I.stalkIdeal_eq_top_iff.mpr he]
    exact hp p h
  obtain ⟨a₀, n, a, ha, ea, eu, hn, h⟩ := exists_stalk_ratio_avoiding I _ hX hf hb₀ hu' hu hq
  exact surfaceCharacter_proper_ratio I χ hχ hX hd hr hf x hu ha hb ea eb eu hn hu' h

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
