/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.AlgebraicCurves.Models.ZeroCycles.IntrinsicPush
public import Nyll.SchemeTheory.Cycles.Zero.ChowDegree
public import Nyll.SchemeTheory.Cycles.Zero.FiniteFieldExtension
public import Mathlib.RingTheory.Int.Basic

/-! # Degree-zero classes under finite extensions of the base field -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.ChowZero

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p] (K : Type u) [Field K] [Finite K] [Algebra k K]

local notation "ι" F:max E:max => Spec.map (CommRingCat.ofHom (algebraMap F E))
local notation "q" E:max => Limits.pullback.snd p (ι k E)

/-- Push a zero-cycle class from a finite extension of constants. -/
def pushExtension : ChowZero (q K) →+ ChowZero p :=
  let := ZeroCycle.finite_specMap (k := k) K
  let f := Limits.pullback.fst p (ι k K)
  intrinsicPush (q K) p f

omit [Finite k] in
/-- On a representative this map is the original cycle pushforward. -/
theorem pushExtension_classOf (a : ZeroCycle (Limits.pullback p (ι k K))) :
    let := ZeroCycle.finite_specMap (k := k) K
    let := LocallyOfFiniteType.jacobsonSpace p
    pushExtension p K (classOf (q K) a) =
      classOf p (ZeroCycle.push (Limits.pullback.fst p (ι k K)) a) := by
  intro hK hX
  rw [pushExtension, intrinsicPush_classOf]

/-- Pushforward multiplies the degree by the degree of the extension. -/
theorem degree_pushExtension (a : ChowZero (q K)) :
    degree p (pushExtension p K a) = Module.finrank k K • degree (q K) a := by
  have := ZeroCycle.finite_specMap (k := k) K
  have := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨a, rfl⟩ := classOf_surjective (q K) a
  rw [pushExtension_classOf, degree_classOf, degree_classOf, ← AddMonoidHom.comp_apply,
    ZeroCycle.degree_push, Limits.pullback.condition, ZeroCycle.degree_comp_specMap,
    AddMonoidHom.smul_apply]

/-- Every zero-cycle class becomes a pushforward after multiplication by
the degree of the extension. -/
theorem exists_pushExtension_eq_finrank_smul (a : ChowZero p) :
    ∃ b : ChowZero (q K), pushExtension p K b = Module.finrank k K • a := by
  have := ZeroCycle.finite_specMap (k := k) K
  have := LocallyOfFiniteType.jacobsonSpace p
  obtain ⟨a, rfl⟩ := classOf_surjective p a
  obtain ⟨b, hb⟩ := ZeroCycle.exists_push_eq_finrank_smul K p a
  exact ⟨classOf (q K) b, by rw [pushExtension_classOf, hb, map_nsmul]⟩

/-- The lift can be taken of the same degree. -/
theorem exists_pushExtension_eq_finrank_smul_same_degree (a : ChowZero p) :
    ∃ b : ChowZero (q K), pushExtension p K b = Module.finrank k K • a ∧
      degree (q K) b = degree p a := by
  have : Module.Finite k K := .of_finite
  obtain ⟨b, hb⟩ := exists_pushExtension_eq_finrank_smul p K a
  refine ⟨b, hb, ?_⟩
  have h := congrArg (degree p) hb
  rw [degree_pushExtension, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Int.natCast_ne_zero.mpr Module.finrank_pos.ne') h

/-- Finiteness of the degree-zero subgroup descends from two extensions of
coprime degrees. This does not require integrality or any assertion about
reciprocity or fundamental groups. -/
theorem finite_degree_ker_of_coprime_extensions
    (L : Type u) [Field L] [Finite L] [Algebra k L]
    (hc : Nat.Coprime (Module.finrank k K) (Module.finrank k L))
    (hK : Finite (degree (q K)).ker) (hL : Finite (degree (q L)).ker) :
    Finite (degree p).ker := by
  have h : IsCoprime (Module.finrank k K : ℤ) (Module.finrank k L : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr hc
  obtain ⟨u, v, huv⟩ := h
  let D := (degree (q K)).ker × (degree (q L)).ker
  let ψ (t : D) := u • pushExtension p K t.1.val + v • pushExtension p L t.2.val
  have hs (a : (degree p).ker) : ∃ t, ψ t = a.val := by
    obtain ⟨b, hb, hb'⟩ := exists_pushExtension_eq_finrank_smul_same_degree p K a.val
    obtain ⟨c, hc, hc'⟩ := exists_pushExtension_eq_finrank_smul_same_degree p L a.val
    refine ⟨(⟨b, hb'.trans a.property⟩, ⟨c, hc'.trans a.property⟩), ?_⟩
    dsimp only [ψ]
    rw [hb, hc, ← natCast_zsmul, ← natCast_zsmul, ← mul_smul, ← mul_smul,
      ← add_zsmul, huv, one_zsmul]
  choose s hs using hs
  exact Finite.of_injective s fun a b hab ↦
    Subtype.ext ((hs a).symm.trans ((congrArg ψ hab).trans (hs b)))

end AlgebraicGeometry.ChowZero
