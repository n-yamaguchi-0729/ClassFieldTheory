/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Chow.PeriodicComplexesDeterminants.ShortExact
public import StacksFrontier.AlgebraicGeometry.Chow.DeterminantsFiniteLength.UnitScaling
public import StacksFrontier.AlgebraicGeometry.Chow.DeterminantsFiniteLength.GammaNatural

/-! # Determinant vectors in exact sequences for the twice iterated residue -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Module.FiniteLength
open scoped TensorProduct

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten.Det

variable {R : Type u} [CommRing R] [IsLocalRing R]

local notation "k" => ResidueField R
local notation "δ" => Module.FiniteLength.determinant R
local notation "ℓ" => moduleLength R

/-- Short exact sequence of finite-length modules, with the maps made explicit. -/
structure Seq (R A B C : Type u) [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] where
  /-- Inclusion. -/
  i : A →ₗ[R] B
  /-- Projection. -/
  p : B →ₗ[R] C
  /-- Injectivity on the left. -/
  inj : Function.Injective i
  /-- Surjectivity on the right. -/
  surj : Function.Surjective p
  /-- Exactness in the middle. -/
  ex : Function.Exact i p
  /-- The source has finite length. -/
  left : IsFiniteLength R A
  /-- The middle module has finite length. -/
  mid : IsFiniteLength R B
  /-- The target has finite length. -/
  right : IsFiniteLength R C

variable {A B C : Type u} [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module R C]

theorem exists_vector (h : IsFiniteLength R A) : ∃ a : δ A, a ≠ 0 := by
  have := Module.nontrivial_of_finrank_pos (by
    rw [finrank_determinant_eq_one h]
    exact Nat.zero_lt_one : 0 < Module.finrank k (δ A))
  exact exists_ne (0 : δ A)

namespace Seq

variable (s : Seq R A B C)

include s in
omit [IsLocalRing R] in
theorem length : ℓ B = ℓ A + ℓ C :=
  exactSequence_moduleLength s.i s.p s.inj s.surj s.ex s.left s.right

/-- Concatenate determinant vectors along a short exact sequence. -/
def join (a : δ A) (c : δ C) : δ B :=
  determinantExactSequenceMap s.i s.p s.inj s.surj s.ex s.left s.mid s.right (a ⊗ₜ[k] c)

theorem join_smul (t : k) (a : δ A) (c : δ C) :
    s.join (t • a) c = t • s.join a c := by
  unfold join
  rw [← TensorProduct.smul_tmul', map_smul]

theorem join_ne_zero {a : δ A} {c : δ C} (ha : a ≠ 0) (hc : c ≠ 0) :
    s.join a c ≠ 0 := by
  let g := determinantExactSequenceMap s.i s.p s.inj s.surj s.ex s.left s.mid s.right
  intro h
  have hg : g = 0 := by
    refine TensorProduct.ext' fun x y => ?_
    obtain ⟨t, rfl⟩ := exists_smul_eq_of_finrank_eq_one (finrank_determinant_eq_one s.left) ha x
    obtain ⟨u, rfl⟩ := exists_smul_eq_of_finrank_eq_one (finrank_determinant_eq_one s.right) hc y
    change g (a ⊗ₜ[k] c) = 0 at h
    rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_smul, map_smul, h,
      smul_zero, smul_zero, LinearMap.zero_apply]
  obtain ⟨b, hb⟩ := exists_vector s.mid
  obtain ⟨v, hv⟩ := (determinantExactSequenceMap_bijective
    s.i s.p s.inj s.surj s.ex s.left s.mid s.right).2 b
  exact hb (hv.symm.trans (DFunLike.congr_fun hg v))

variable {D E F G H I : Type u} [AddCommGroup D] [Module R D] [AddCommGroup E] [Module R E]
    [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
    [AddCommGroup I] [Module R I]

/-- The sign from interchanging the two middle determinant factors in a nine-term diagram. -/
theorem grid (m : Seq R D E F) (b : Seq R G H I) (l : Seq R A D G)
    (n : Seq R B E H) (r : Seq R C F I)
    (h₁ : m.i.comp l.i = n.i.comp s.i) (h₂ : m.p.comp n.i = r.i.comp s.p)
    (h₃ : b.i.comp l.p = n.p.comp m.i) (h₄ : b.p.comp n.p = r.p.comp m.p)
    (x : δ A) (y : δ C) (z : δ G) (w : δ I) :
    n.join (s.join x y) (b.join z w) =
      (-1 : k) ^ (ℓ C * ℓ G) • m.join (l.join x z) (r.join y w) := by
  have h := determinantExactSequenceMap_three_by_three s.i s.p m.i m.p b.i b.p
    l.i n.i r.i l.p n.p r.p s.inj s.surj s.ex m.inj m.surj m.ex b.inj b.surj b.ex
    l.inj l.surj l.ex n.inj n.surj n.ex r.inj r.surj r.ex h₁ h₂ h₃ h₄
    s.left s.mid s.right m.left m.mid m.right b.left b.mid b.right
  have e := DFunLike.congr_fun h ((x ⊗ₜ[k] y) ⊗ₜ[k] (z ⊗ₜ[k] w))
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, signedTensorInterchange,
    LinearMap.smul_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.trans_apply,
    TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul, LinearEquiv.lTensor_tmul,
    LinearEquiv.rTensor_tmul, TensorProduct.comm_tmul, map_smul] at e
  exact e

end Seq

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Det
