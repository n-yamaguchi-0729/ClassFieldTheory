/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportNormal
public import Nyll.SchemeTheory.Divisors.PointIdealStalk

/-! # One ideal sheaf for finitely many branch conditions -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X : Scheme.{u}} {ι : Type*} [Finite ι] (p : ι → closedPoints X)
    (hp : Function.Injective p) (e : ι → ℕ)

/-- The product of the powers of the defining ideals of the marked points. -/
def branchModulus : X.IdealSheafData :=
  let := Fintype.ofFinite ι
  ∏ i, (X.fromSpecResidueField (p i).val).ker ^ e i

private theorem point_kernel_off (x : closedPoints X) (z : X) (hz : z ≠ x.val) :
    (X.fromSpecResidueField x.val).ker.stalkIdeal z = ⊤ := by
  apply IdealSheafData.stalkIdeal_eq_top_of_notMem_support
  have hc := mem_closedPoints_iff.mp x.property
  change z ∉ ((X.fromSpecResidueField x.val).ker.support : Set X)
  rw [Scheme.Hom.support_ker, Scheme.range_fromSpecResidueField, hc.closure_eq]
  exact hz

private theorem point_kernel_at (x : closedPoints X) :
    (X.fromSpecResidueField x.val).ker.stalkIdeal x.val =
      maximalIdeal (X.presheaf.stalk x.val) := by
  have : IsClosedImmersion (X.fromSpecResidueField x.val) :=
    isClosed_singleton_iff_isClosedImmersion.mp (mem_closedPoints_iff.mp x.property)
  have h := Scheme.Hom.ker_stalkIdeal_closedPoint (K := X.residueField x.val)
    (X.fromSpecResidueField x.val)
  erw [Scheme.fromSpecResidueField_apply] at h
  exact h

include hp in
theorem branchModulus_stalk_at (i : ι) :
    (branchModulus p e).stalkIdeal (p i).val =
      maximalIdeal (X.presheaf.stalk (p i).val) ^ e i := by
  classical
  let := Fintype.ofFinite ι
  unfold branchModulus
  rw [IdealSheafData.stalkIdeal_finset_prod,
    Finset.prod_eq_single_of_mem i (Finset.mem_univ i)]
  · rw [IdealSheafData.stalkIdeal_pow, point_kernel_at]
  intro j _ hj
  have h : (p i).val ≠ (p j).val := fun h => hj (hp (Subtype.ext h.symm))
  rw [IdealSheafData.stalkIdeal_pow, point_kernel_off (p j) _ h, Ideal.top_pow,
    Ideal.one_eq_top]

theorem branchModulus_stalk_off (z : X) (hz : z ∉ Set.range (fun i => (p i).val)) :
    (branchModulus p e).stalkIdeal z = ⊤ := by
  let := Fintype.ofFinite ι
  unfold branchModulus
  rw [IdealSheafData.stalkIdeal_finset_prod, ← Ideal.one_eq_top]
  exact Finset.prod_eq_one fun i _ => by
    rw [IdealSheafData.stalkIdeal_pow, point_kernel_off (p i) z (fun h => hz ⟨i, h.symm⟩),
      Ideal.top_pow, Ideal.one_eq_top]

theorem branchModulus_avoids_generic [IsIntegral X] (hd : height (genericPoint X) = 1) :
    genericPoint X ∉ (branchModulus p e).support := by
  apply (IdealSheafData.stalkIdeal_eq_top_iff _).mp
  apply branchModulus_stalk_off
  rintro ⟨i, hi⟩
  exact (genericOne hd).not_isClosed
    (show IsClosed ({genericPoint X} : Set X) from hi ▸ mem_closedPoints_iff.mp (p i).property)

include hp in
theorem mem_branchModulus_support_iff (z : X) :
    z ∈ (branchModulus p e).support ↔ ∃ i, (p i).val = z ∧ 0 < e i := by
  constructor
  · intro hz
    have hz' : z ∈ Set.range (fun i => (p i).val) := by
      by_contra h
      exact (IdealSheafData.stalkIdeal_eq_top_iff _).mp (branchModulus_stalk_off p e z h) hz
    obtain ⟨i, rfl⟩ := hz'
    refine ⟨i, rfl, Nat.pos_of_ne_zero fun he => ?_⟩
    apply (IdealSheafData.stalkIdeal_eq_top_iff _).mp _ hz
    rw [branchModulus_stalk_at p hp e, he, pow_zero, Ideal.one_eq_top]
  rintro ⟨i, rfl, hi⟩
  by_contra h
  have he := (IdealSheafData.stalkIdeal_eq_top_iff _).mpr h
  rw [branchModulus_stalk_at p hp e, Ideal.pow_eq_top_iff] at he
  exact (maximalIdeal.isMaximal _).ne_top (he.resolve_right hi.ne')

include hp in
theorem exists_branchModulus_of_local_ideals [IsIntegral X] [IsNormal X]
    [IsLocallyNoetherian X] (hd : height (genericPoint X) = 1)
    (I : ∀ i, Ideal (X.presheaf.stalk (p i).val)) (hI : ∀ i, I i ≠ ⊥) :
    ∃ J : X.IdealSheafData, genericPoint X ∉ J.support ∧
      (∀ i, J.stalkIdeal (p i).val = I i) ∧
      ∀ z : X, z ∉ Set.range (fun i => (p i).val) → J.stalkIdeal z = ⊤ := by
  have h (i : ι) : ∃ n : ℕ, maximalIdeal (X.presheaf.stalk (p i).val) ^ n = I i := by
    let := dvr_closedPoint hd (p i)
    obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (X.presheaf.stalk (p i).val)
    obtain ⟨n, hn⟩ := IsDiscreteValuationRing.ideal_eq_span_pow_irreducible (hI i) hπ
    exact ⟨n, by rw [hπ.maximalIdeal_eq, Ideal.span_singleton_pow, hn]⟩
  choose n hn using h
  exact ⟨branchModulus p n, branchModulus_avoids_generic p n hd,
    fun i => (branchModulus_stalk_at p hp n i).trans (hn i), branchModulus_stalk_off p n⟩

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
