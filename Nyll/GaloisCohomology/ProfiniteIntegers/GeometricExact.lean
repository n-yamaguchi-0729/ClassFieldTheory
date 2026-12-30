/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.ProfiniteIntegers.GeometricOpenSubgroup
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-! # Topological geometric exactness for additive class groups -/

public section

namespace ClassFormation

variable {A G : Type*} [AddCommGroup A] [TopologicalSpace A]
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (d : A →+ ℤ) (ρ : A →+ Additive G) (δ : G →ₜ* Multiplicative ZHat)
    (hδ : ∀ a, (δ (ρ a).toMul).toAdd = (d a : ZHat))
    (hc : Continuous ρ) (hi : Function.Injective ρ) (hd : DenseRange ρ)
    (hk : IsCompact (d.ker : Set A))

local notation "D" => MonoidHom.toAdditiveLeft δ.toMonoidHom

include hδ hc hd hk in
/-- Every point of integral degree lifts, with the prescribed degree.
Injectivity is unnecessary for this assertion. -/
theorem exists_of_integral_degree {t : A} (ht : 0 < d t) (x : Additive G)
    (n : ℤ) (hn : D x = (n : ZHat)) : ∃ a, d a = n ∧ ρ a = x := by
  have hclosed : IsClosed (d.toMultiplicative.ker.map ρ.toMultiplicativeLeft : Set G) :=
    (hk.image (continuous_toMul.comp hc)).isClosed
  obtain ⟨a, he, ha⟩ := integral_fiber_of_closed_image d.toMultiplicative
    ρ.toMultiplicativeLeft δ (fun a ↦ hδ a.toAdd) (t := Multiplicative.ofAdd t) ht hclosed
    x.toMul (hd x) n hn
  exact ⟨a.toAdd, he, Additive.toMul.injective ha⟩

include hδ hc hd hk in
theorem exact_of_compact_degree_zero {t : A} (ht : 0 < d t) :
    Function.Exact ρ (degreeModInt.comp D) := by
  intro x
  rw [AddMonoidHom.comp_apply, degreeModInt_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨a, _, ha⟩ := exists_of_integral_degree d ρ δ hδ hc hd hk ht x n hn.symm
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    exact ⟨_, (hδ a).symm⟩

include hδ hc hi hd hk in
/-- The restriction of the class map to the degree-zero part is a
homeomorphism, even for infinite compact degree-zero groups. -/
theorem exists_degree_zero_equiv {t : A} (ht : 0 < d t) :
    ∃ e : d.ker ≃ₜ+ (D).ker, ∀ a, (e a).val = ρ a.val := by
  let u : d.ker →+ (D).ker := (ρ.comp d.ker.subtype).codRestrict _ fun a ↦ by
    change D (ρ a.val) = 0
    exact (hδ a.val).trans (by rw [AddMonoidHom.mem_ker.mp a.property, Int.cast_zero])
  have hu : Function.Bijective u := by
    constructor
    · intro x y e
      exact Subtype.ext (hi (congrArg Subtype.val e))
    · intro x
      have hx : D x.val = (0 : ℤ) := by
        rw [Int.cast_zero]
        exact x.property
      obtain ⟨a, he, ha⟩ := exists_of_integral_degree d ρ δ hδ hc hd hk ht x.val 0 hx
      exact ⟨⟨a, he⟩, Subtype.ext ha⟩
  let e := AddEquiv.ofBijective u hu
  have h : Continuous e := by
    apply Continuous.subtype_mk
    exact hc.comp continuous_subtypeVal
  have : CompactSpace d.ker := isCompact_iff_compactSpace.mp hk
  have : T2Space (Additive G) := inferInstanceAs (T2Space G)
  exact ⟨⟨e, h, Continuous.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) h⟩,
    fun _ ↦ rfl⟩

end ClassFormation
