/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.RingTheory.CurveCovers.DualTransition
public import Nyll.SchemeTheory.RingTheory.CurveCovers.GenericDiagonal

/-! # A uniform bound for the splitting weights

The denominator on each chart comes from the fixed base curve. The bound
therefore holds simultaneously for every finite étale cover of that curve,
without an assumption on the order of its monodromy group.
-/

@[expose] public section

noncomputable section

namespace Algebra.CurveCovers

open Polynomial

variable {k S T F : Type*} [Field k] [CommRing S] [CommRing T] [Field F]
  [Algebra k S] [Algebra k T] [Algebra k F] [Algebra k[X] S] [Algebra k[X] T]
  [IsScalarTower k k[X] S] [IsScalarTower k k[X] T]

namespace AffinePair

variable {P : AffinePair k S T F} {ι : Type*}

omit [IsScalarTower k k[X] S] [IsScalarTower k k[X] T] in
private lemma reverse_right (P : AffinePair k S T F) (p : k[X]) :
    aeval P.t p.reverse = P.t ^ p.natDegree * aeval P.u p := by
  let := invertibleOfNonzero P.u_ne
  have ht : P.t = ⅟P.u := by
    apply mul_right_cancel₀ P.u_ne
    rw [P.tu, invOf_mul_self]
  have he : aeval P.u p = aeval P.t p.reverse * P.u ^ p.natDegree := by
    conv_rhs => rw [ht, aeval_def]
    rw [aeval_def, eval₂_reverse_mul_pow]
  rw [he, mul_left_comm, P.cancel, mul_one]

private lemma bound_of_dual [FaithfulSMul k[X] T] {x : S} {y : T}
    {d f : k[X]} {n : ℕ} (hf : f ≠ 0) (hx : x ≠ 0)
    (h : P.t ^ n * P.r (algebraMap k[X] T f) * P.l x =
      P.l (algebraMap k[X] S d) * P.r y) :
    n ≤ d.natDegree + f.natDegree := by
  by_contra! hlt
  obtain ⟨a, ha⟩ : ∃ a : ℕ, n = d.natDegree + (1 + a + f.natDegree) :=
    ⟨n - (d.natDegree + f.natDegree + 1), by omega⟩
  let z := (X ^ a * f.reverse) • x
  have hz : P.l z = P.t ^ a * (P.t ^ f.natDegree * P.r (algebraMap k[X] T f)) * P.l x := by
    unfold z
    rw [Algebra.smul_def, map_mul, P.left_poly, map_mul, map_pow, aeval_X,
      reverse_right, P.right_poly]
  have hz0 : z = 0 := by
    apply P.neg z (d.reverse • y)
    change P.t * P.l z = _
    apply mul_left_cancel₀ (pow_ne_zero d.natDegree P.t_ne)
    rw [hz, Algebra.smul_def, map_mul P.r, P.right_poly d.reverse]
    rw [ha, pow_add, pow_add, pow_add, pow_one, P.left_poly, P.reversal] at h
    simpa only [mul_assoc] using h
  have hl : P.l x ≠ 0 := (map_ne_zero_iff P.l P.il).mpr hx
  have hr : P.r (algebraMap k[X] T f) ≠ 0 :=
    (map_ne_zero_iff P.r P.ir).mpr
      ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective k[X] T)).mpr hf)
  rw [hz0, map_zero] at hz
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero a P.t_ne)
    (mul_ne_zero (pow_ne_zero _ P.t_ne) hr)) hl hz.symm

/-- A weight bound using only the two cleared denominators. -/
theorem SplitBasis.weight_le [Finite ι] (B : P.SplitBasis ι)
    [IsDomain S] [Module.Finite k[X] S] [FaithfulSMul k[X] S] [FaithfulSMul k[X] T]
    {d f : k[X]} (hd : d ≠ 0) (hf : f ≠ 0)
    (h₀ : HasDiagonal k[X] S d) (h₁ : HasDiagonal k[X] T f) (i : ι) :
    B.w i ≤ d.natDegree + f.natDegree := by
  let := Fintype.ofFinite ι
  obtain ⟨c, hne, hc, hc'⟩ := h₀.coordinates_ne_zero B.b hd
  obtain ⟨z, hz, hz'⟩ := h₁.coordinates B.e
  exact bound_of_dual hf (hne i) (B.compare_dual hc hc' hz hz' i)

end AffinePair

end Algebra.CurveCovers
