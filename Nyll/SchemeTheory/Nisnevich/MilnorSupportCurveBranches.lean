/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCurveModulus
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceBoundaryFinite
public import Nyll.SchemeTheory.Divisors.StalkIdealExt

/-! # Recovering a modulus from its branch depths

The support and positive depths on it determine the entire ideal
sheaf of a normal integral curve, including nilpotent thicknesses.
-/

public section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X : Scheme.{u}} {ι : Type*} [Finite ι] (p : ι → closedPoints X)
    (hp : Function.Injective p) (e e' : ι → ℕ)

include hp in
theorem branchModulus_le_iff_stalk (J : X.IdealSheafData) :
    J ≤ branchModulus p e ↔ ∀ i, J.stalkIdeal (p i).val ≤
      maximalIdeal (X.presheaf.stalk (p i).val) ^ e i := by
  rw [IdealSheafData.le_iff_stalkIdeal_le]
  constructor
  · intro h i
    rw [← branchModulus_stalk_at p hp e]
    exact h _
  intro h x
  by_cases hx : x ∈ Set.range (fun i => (p i).val)
  · obtain ⟨i, rfl⟩ := hx
    rw [branchModulus_stalk_at p hp e]
    exact h i
  rw [branchModulus_stalk_off p e x hx]
  exact le_top

variable [IsIntegral X] [IsNormal X] [IsLocallyNoetherian X]
    (hd : height (genericPoint X) = 1)

include hp hd in
theorem branchModulus_le_iff :
    branchModulus p e' ≤ branchModulus p e ↔ e ≤ e' := by
  rw [branchModulus_le_iff_stalk p hp e]
  refine forall_congr' fun i => ?_
  let := dvr_closedPoint hd (p i)
  rw [branchModulus_stalk_at p hp e', ← IsDiscreteValuationRing.idealOrderIsoENat_symm_apply_coe,
    ← IsDiscreteValuationRing.idealOrderIsoENat_symm_apply_coe, OrderIso.le_iff_le]
  exact (Nat.cast_le (α := ENat)).trans Iff.rfl

include hp hd in
theorem existsUnique_branchModulus (J : X.IdealSheafData) (hJ : genericPoint X ∉ J.support)
    (hs : (J.support : Set X) = Set.range (fun i => (p i).val)) :
    ∃! n : ι → ℕ, (∀ i, 0 < n i) ∧ branchModulus p n = J := by
  have he (i : ι) : ∃ n : ℕ, maximalIdeal (X.presheaf.stalk (p i).val) ^ n =
      J.stalkIdeal (p i).val := by
    let := dvr_closedPoint hd (p i)
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk (p i).val)
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible
      (stalkIdeal_ne_bot_of_generic J hJ (p i).val) hπ
    exact ⟨n, by rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, hn]⟩
  choose n hn using he
  have hne (i : ι) : (p i).val ∈ J.support := by
    change (p i).val ∈ (J.support : Set X)
    rw [hs]
    exact ⟨i, rfl⟩
  have h : branchModulus p n = J := by
    apply IdealSheafData.ext_of_stalkIdeal_eq
    intro x
    by_cases hx : x ∈ Set.range (fun i => (p i).val)
    · obtain ⟨i, rfl⟩ := hx
      exact (branchModulus_stalk_at p hp n i).trans (hn i)
    rw [branchModulus_stalk_off p n x hx]
    exact (J.stalkIdeal_eq_top_of_notMem_support (show x ∉ (J.support : Set X) by
      rwa [hs])).symm
  refine ⟨n, ⟨fun i => Nat.pos_of_ne_zero fun hi => ?_, h⟩, ?_⟩
  · apply stalkIdeal_ne_top_of_mem J _ (hne i)
    rw [← hn, hi, pow_zero, Ideal.one_eq_top]
  rintro m ⟨_, hm⟩
  exact le_antisymm ((branchModulus_le_iff p hp m n hd).mp (h.trans hm.symm).le)
    ((branchModulus_le_iff p hp n m hd).mp (hm.trans h.symm).le)

include hd in
theorem existsUnique_boundary_depths [NoetherianSpace X] (J : X.IdealSheafData)
    (hJ : genericPoint X ∉ J.support) :
    let := boundary_finite hd J hJ
    ∃! n : Boundary J → ℕ, (∀ i, 0 < n i) ∧ branchModulus (fun i => i.val) n = J := by
  let := boundary_finite hd J hJ
  apply existsUnique_branchModulus (fun i : Boundary J => i.val) Subtype.val_injective hd J hJ
  ext x
  constructor
  · intro hx
    have hc := isClosed_of_strict_specialization hd.le (genericPoint_specializes x)
      (fun he => hJ (he.symm ▸ hx))
    exact ⟨⟨⟨x, mem_closedPoints_iff.mpr hc⟩, hx⟩, rfl⟩
  rintro ⟨i, rfl⟩
  exact i.property

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
