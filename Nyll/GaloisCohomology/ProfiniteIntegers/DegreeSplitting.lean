/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.ProfiniteIntegers.ProfiniteInteger
public import Nyll.GaloisCohomology.ProfiniteIntegers.Hopfian
public import Nyll.ProCGroups.Completion.ProfiniteIntegerRecognition
public import Nyll.ProCGroups.Completion.ProfinitePowers

/-! # Splitting a profinite degree map with open image -/

@[expose] public section

noncomputable section

universe u

open Multiplicative ProCGroups ProCGroups.Completion

namespace ClassFormation

local notation "Z" => Multiplicative ZHat

/-- Change from the closure model to the inverse limit, preserving one. -/
theorem exists_profiniteIntegerEquiv :
    ∃ e : Z ≃ₜ* Multiplicative ProfiniteInteger, e (ofAdd 1) = ofAdd 1 := by
  apply exists_profiniteInteger_equiv_of_generator_and_quotient_orders (ofAdd (1 : ZHat))
    zHatOne_topologicallyGenerates
  intro n hn
  let : NeZero n := ⟨hn.ne'⟩
  let r : Z →ₜ* Multiplicative (ZMod n) :=
    ⟨(zHatReduction n hn).toAddMonoidHom.toMultiplicative, (zHatReduction n hn).continuous⟩
  have hr : Function.Surjective r := fun a => by
    obtain ⟨t, ht⟩ := zHatReduction_surjective n hn a.toAdd
    exact ⟨ofAdd t, congrArg ofAdd ht⟩
  refine ⟨ProC.OpenNormalSubgroup.ker r, ?_⟩
  change Nat.card (Z ⧸ r.toMonoidHom.ker) = n
  rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective r.toMonoidHom hr).toEquiv]
  exact (Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod n) ≃ ZMod n)).trans
    (by rw [Nat.card_eq_fintype_card, ZMod.card])

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [TotallyDisconnectedSpace G] (δ : G →ₜ* Z)

/-- Lift the whole procyclic line through a given group element. -/
theorem exists_power_of_degree (a : G) :
    ∃ s : Z →ₜ* G, s (ofAdd 1) = a ∧ ∀ t, (δ (s t)).toAdd = t.toAdd * (δ a).toAdd := by
  obtain ⟨e, he⟩ := exists_profiniteIntegerEquiv
  let s := (profinitePowerHom a).comp
    (⟨e.toMonoidHom, e.continuous⟩ : Z →ₜ* Multiplicative ProfiniteInteger)
  have hs : s (ofAdd 1) = a := by
    change profinitePowerHom a (e (ofAdd 1)) = a
    rw [he, profinitePowerHom_one]
  refine ⟨s, hs, fun t => ?_⟩
  rw [← hs]
  exact zHat_apply_eq_mul (δ.comp s).toMonoidHom (δ.comp s).continuous t

local notation "R" => Subgroup.toAddSubgroup' (MonoidHom.range (ContinuousMonoidHom.toMonoidHom δ))

theorem isOpen_degreeRange {d : ℕ} (hd : 0 < d)
    (h : ∃ a : G, (δ a).toAdd = d) :
    IsOpen (R : Set ZHat) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨s, -, hs⟩ := exists_power_of_degree δ a
  have hl : (zHatMulNat d).toAddMonoidHom.range ≤ R := by
    rintro _ ⟨t, rfl⟩
    refine ⟨s (ofAdd t), Multiplicative.toAdd.injective ?_⟩
    change (δ (s (ofAdd t))).toAdd = d • t
    rw [hs, ha, toAdd_ofAdd, nsmul_eq_mul, mul_comm]
  apply AddSubgroup.isOpen_mono hl
  rw [zHatMulNat_range_eq_ker_reduction d hd]
  exact (isOpen_discrete ({0} : Set (ZMod d))).preimage (zHatReduction d hd).continuous


section Abelian

variable {A : Type u} [CommGroup A] [TopologicalSpace A] [IsTopologicalGroup A] [CompactSpace A]
    [T2Space A] [TotallyDisconnectedSpace A] (π : A →ₜ* Z)

local notation "D" => Subgroup.toAddSubgroup' (MonoidHom.range (ContinuousMonoidHom.toMonoidHom π))
local notation "K" => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom π)

/-- Split a degree homomorphism over its actual open image.
The degree on the procyclic factor is multiplication by the index. -/
theorem exists_degree_product (ho : IsOpen (D : Set ZHat)) :
    ∃ e : (Z × K) ≃ₜ* A, (∀ z k, (π (e (z, k))).toAdd = zHatMulNat (D).index z.toAdd) ∧
      ∀ k, e (1, k) = k.val := by
  let d := (D).index
  have := AddSubgroup.quotient_finite_of_isOpen D ho
  have hd : 0 < d := Nat.pos_of_ne_zero (D).index_ne_zero_of_finite
  have he : D = (zHatMulNat d).toAddMonoidHom.range :=
    zHatAddSubgroup_eq_mulNat_range_of_finite_quotient _
  have hm : (d : ZHat) ∈ D := by
    rw [he]
    exact ⟨1, by change d • (1 : ZHat) = _; rw [nsmul_eq_mul, mul_one]⟩
  obtain ⟨a, ha⟩ := hm
  obtain ⟨s, -, hs⟩ := exists_power_of_degree π a
  let f : (Z × K) →* A :=
    { toFun := fun t => s t.1 * t.2.val
      map_one' := by
          simp only [ContinuousMonoidHom.coe_toMonoidHom, Prod.fst_one, map_one, Prod.snd_one,
            OneMemClass.coe_one, mul_one]
      map_mul' := fun x y => by
          simp only [ContinuousMonoidHom.coe_toMonoidHom, Prod.fst_mul, map_mul, Prod.snd_mul,
            Subgroup.coe_mul, mul_mul_mul_comm] }
  have hv (z : Z) (k : K) : (π (f (z, k))).toAdd = zHatMulNat d z.toAdd := by
    change (π (s z * k.val)).toAdd = _
    have hk : π k.val = 1 := k.property
    rw [map_mul, hk, mul_one, hs, show π a = ofAdd (d : ZHat) from ha, toAdd_ofAdd,
      zHatMulNat_apply, nsmul_eq_mul, mul_comm]
  have hi : Function.Injective f := by
    rintro ⟨z, k⟩ ⟨w, l⟩ h
    have hz := zHatMulNat_injective hd
      ((hv z k).symm.trans ((congrArg (fun b => (π b).toAdd) h).trans (hv w l)))
    obtain rfl := Multiplicative.toAdd.injective hz
    exact Prod.ext rfl (Subtype.ext (mul_left_cancel (show s z * k.val = s z * l.val from h)))
  have ht : Function.Surjective f := by
    intro b
    have hb : (π b).toAdd ∈ D := ⟨b, rfl⟩
    rw [he] at hb
    obtain ⟨t, ht⟩ := hb
    let z := ofAdd t
    have heq : π (s z) = π b := by
      apply Multiplicative.toAdd.injective
      rw [hs, show π a = ofAdd (d : ZHat) from ha, toAdd_ofAdd, mul_comm]
      exact (nsmul_eq_mul d t).symm.trans ht
    refine ⟨(z, ⟨(s z)⁻¹ * b, ?_⟩), mul_inv_cancel_left _ _⟩
    change π ((s z)⁻¹ * b) = 1
    rw [map_mul, map_inv, heq, inv_mul_cancel]
  have : CompactSpace K := isCompact_iff_compactSpace.mp (π.isClosed_ker.isCompact)
  have hc : Continuous f :=
    (s.continuous.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd)
  exact ⟨ContinuousMulEquiv.ofBijectiveCompactToT2 f hc ⟨hi, ht⟩, hv,
    fun k => by change s 1 * k.val = _; rw [map_one, one_mul]⟩

end Abelian

end ClassFormation
