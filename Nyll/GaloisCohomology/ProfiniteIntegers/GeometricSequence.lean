/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.ProfiniteIntegers.DegreeApproximation
public import Nyll.GaloisCohomology.ProfiniteIntegers.DegreeCokernel
public import Mathlib.Algebra.Exact.Basic

/-! # The geometric reciprocity sequence with compact degree-zero part

Closedness of the image in degree zero is enough, so this applies to
infinite compact groups of local units as well as to finite ray groups.
The degree is allowed to have image of nontrivial index.
-/

@[expose] public section

noncomputable section

namespace ClassFormation

open Multiplicative

variable {A G : Type*} [Group A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (d : A →* Multiplicative ℤ) (f : A →* G) (δ : G →ₜ* Multiplicative ZHat)
    (hδ : ∀ a, (δ (f a)).toAdd = ((d a).toAdd : ZHat))

/-- Profinite degree modulo the image of the ordinary integers. -/
def degreeDefect : G →* Multiplicative (ZHat ⧸ (Int.castRingHom ZHat).toAddMonoidHom.range) :=
  degreeModInt.toMultiplicative.comp δ.toMonoidHom

omit [IsTopologicalGroup G] [T2Space G] [TotallyDisconnectedSpace G] in
include hδ in
/-- A single element of positive degree implies that every degree class
modulo the integers occurs. -/
theorem degreeDefect_surjective {t : A} (ht : 0 < (d t).toAdd) :
    Function.Surjective (degreeDefect δ) := by
  let r := (d t).toAdd
  let D : Additive G →+ ZHat := δ.toMonoidHom.toAdditive
  have hc : Continuous D := continuous_toAdd.comp (δ.continuous.comp continuous_toMul)
  have he : D (Additive.ofMul (f t)) = (r.toNat : ZHat) := by
    exact (hδ t).trans ((congrArg (Int.cast : ℤ → ZHat)
      (Int.toNat_of_nonneg ht.le).symm).trans (Int.cast_natCast _))
  have hs := surjective_degreeModInt_comp D (isCompact_range hc).isClosed
    (Int.pos_iff_toNat_pos.mp ht) he
  intro y
  obtain ⟨a, ha⟩ := hs y.toAdd
  exact ⟨a.toMul, Multiplicative.ext ha⟩

include hδ in
/-- Closedness of the geometric image suffices to identify the integral
fibres of the arithmetic degree inside the closure of the image. -/
theorem integral_fiber_of_closed_image {t : A} (ht : 0 < (d t).toAdd)
    (hc : IsClosed (d.ker.map f : Set G)) (x : G) (hx : x ∈ closure (Set.range f))
    (n : ℤ) (hn : (δ x).toAdd = (n : ZHat)) :
    ∃ a, (d a).toAdd = n ∧ f a = x := by
  obtain ⟨U, _⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (G := G) isOpen_univ (Set.mem_univ _)
  obtain ⟨b, hb, -⟩ := exists_degree_representative d f δ hδ ht U hx n hn
  have hx : x / f b ∈ d.ker.map f := by
    by_contra h
    have ho : IsOpen {g : G | (x * g) / f b ∉ d.ker.map f} :=
      hc.isOpen_compl.preimage ((continuous_const.mul continuous_id).div_const _)
    have h1 : (1 : G) ∈ {g : G | (x * g) / f b ∉ d.ker.map f} := by
      change x * 1 / f b ∉ d.ker.map f
      rwa [mul_one]
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho h1
    obtain ⟨a, ha, hv⟩ := exists_degree_representative d f δ hδ ht V hx n hn
    have hnot : x * (x⁻¹ * f a) / f b ∉ d.ker.map f := hV hv
    rw [mul_inv_cancel_left] at hnot
    exact hnot ⟨a / b, by
      change d (a / b) = 1
      rw [map_div, Multiplicative.ext (ha.trans hb.symm), div_self'], map_div _ _ _⟩
  obtain ⟨a, ha, he⟩ := hx
  refine ⟨a * b, ?_, ?_⟩
  · rw [map_mul, MonoidHom.mem_ker.mp ha, one_mul, hb]
  · rw [map_mul, he, div_mul_cancel]

include hδ in
/-- The cokernel and the isomorphism on degree-zero groups, with the
inclusion and projection both specified. -/
theorem geometric_sequence (hi : Function.Injective f) (hd : DenseRange f)
    (hc : IsClosed (d.ker.map f : Set G)) {t : A} (ht : 0 < (d t).toAdd) :
    Function.MulExact f (degreeDefect δ) ∧ Function.Surjective (degreeDefect δ) ∧
      ∃ e : d.ker ≃* δ.toMonoidHom.ker, ∀ a, (e a).val = f a.val := by
  have lift (x : G) := integral_fiber_of_closed_image d f δ hδ ht hc x (hd x)
  refine ⟨?_, degreeDefect_surjective d f δ hδ ht, ?_⟩
  · intro g
    change degreeModInt (δ g).toAdd = 0 ↔ _
    rw [degreeModInt_eq_zero_iff]
    constructor
    · rintro ⟨n, hn⟩
      obtain ⟨a, _, ha⟩ := lift g n hn.symm
      exact ⟨a, ha⟩
    · rintro ⟨a, rfl⟩
      exact ⟨_, (hδ a).symm⟩
  · let φ : d.ker →* δ.toMonoidHom.ker := (f.comp d.ker.subtype).codRestrict _ fun a ↦ by
      change δ (f a.val) = 1
      apply Multiplicative.ext
      rw [hδ, MonoidHom.mem_ker.mp a.property, toAdd_one, Int.cast_zero, toAdd_one]
    refine ⟨MulEquiv.ofBijective φ ⟨?_, ?_⟩, fun _ ↦ rfl⟩
    · exact fun _ _ h ↦ Subtype.ext (hi (congrArg Subtype.val h))
    · intro x
      have hx : δ x.val = 1 := x.property
      obtain ⟨a, ha, he⟩ := lift x.val 0 (by rw [hx, toAdd_one, Int.cast_zero])
      exact ⟨⟨a, Multiplicative.ext ha⟩, Subtype.ext he⟩

end ClassFormation
