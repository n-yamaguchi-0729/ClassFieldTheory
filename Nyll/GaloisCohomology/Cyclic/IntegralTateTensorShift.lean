module

/-
Copyright (c) 2026 Naganori Yamaguchi (https://github.com/n-yamaguchi-0729). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Naganori Yamaguchi (assisted by OpenAI Codex)
-/

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.RepresentationTheory.Coinduced
public import Mathlib.RepresentationTheory.FiniteIndex
public import Nyll.GaloisCohomology.Cyclic.IntegralTateExactness
public import Nyll.GaloisCohomology.Cyclic.IntegralTateTraceVanishing
public import Nyll.GaloisCohomology.Cyclic.TateCoinducedVanishing
public import Nyll.GaloisCohomology.GroupTheory.CoinducedShiftNaturality
public import Nyll.GaloisCohomology.GroupTheory.InducedShiftNaturality
public import Nyll.GaloisCohomology.GroupTheory.TensorShiftExactness

/-!
# Integral Tate cohomology of the tensor dimension shifts

The projection onto the identity coordinate of coinduction has trace equal
to the identity. This remains true after tensoring with any representation.
The tensor dimension shifts use the connecting maps in the resulting exact
sequences and the vanishing of their induced or coinduced middle terms.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits
open scoped RepTensor BigOperators TensorProduct

namespace IntegralGroupCohomology.Universe

variable {G : Type u} [Group G] [Fintype G]

/-- A trace identity also gives Tate acyclicity after diagonal tensoring. -/
theorem tate_tensor_isZero_of_trace_identity (A C : Rep.{u} ℤ G) (p : C →ₗ[ℤ] C)
    (hp : ∀ a : C, a = ∑ g : G, C.ρ g⁻¹ (p (C.ρ g a))) (n : ℤ) :
    IsZero (tate (A ⊗ᵣ C) n) := by
  refine tate_isZero_of_trace_identity (A ⊗ᵣ C) (p.lTensor A) ?_ n
  intro z
  induction z using TensorProduct.inductionOn with
  | add x y hx hy =>
    refine (congrArg₂ (· + ·) hx hy).trans ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun g _ => by erw [map_add, map_add, map_add]
  | tmul a c =>
    refine (congrArg (fun v : C => a ⊗ₜ[ℤ] v) (hp c)).trans ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    change _ = TensorProduct.map (A.ρ g⁻¹) (C.ρ g⁻¹)
      ((p.lTensor A) (TensorProduct.map (A.ρ g) (C.ρ g) (a ⊗ₜ[ℤ] c)))
    rw [TensorProduct.map_tmul, LinearMap.lTensor_tmul, TensorProduct.map_tmul]
    have cancel : A.ρ g⁻¹ (A.ρ g a) = a := by
      rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one]
      rfl
    rw [cancel]

/-- The diagonal tensor with a representation coinduced from the trivial
subgroup is Tate acyclic in every degree. -/
theorem tate_tensorCoindBot_isZero (A : Rep.{u} ℤ G) (B : Rep.{u} ℤ (⊥ : Subgroup G))
    (n : ℤ) : IsZero (tate (A ⊗ᵣ Rep.coind (⊥ : Subgroup G).subtype B) n) := by
  classical
  let C := Rep.coind (⊥ : Subgroup G).subtype B
  let : Module ℤ C := C.hV2
  let coord (h : G) : C →ₗ[ℤ] B :=
    (LinearMap.proj h).comp (Representation.coindV (⊥ : Subgroup G).subtype B.ρ).subtype
  let projector := (Rep.coindPoint B).comp (coord 1)
  refine tate_tensor_isZero_of_trace_identity A C projector ?_ n
  intro f
  apply Subtype.ext
  funext h
  change f.val h = coord h (∑ g : G, C.ρ g⁻¹ (projector (C.ρ g f)))
  rw [map_sum]
  symm
  rw [Fintype.sum_eq_single h]
  · change (Rep.coindPoint B (f.val (1 * h))).val (h * h⁻¹) = _
    rw [Rep.coindPoint_apply, one_mul, ite_eq_left (mul_inv_cancel h)]
  · intro g ne
    change (Rep.coindPoint B (f.val (1 * g))).val (h * g⁻¹) = 0
    rw [Rep.coindPoint_apply]
    exact ite_eq_right fun eq => ne (mul_inv_eq_one.mp eq).symm

/-- The same vanishing holds for induction via the finite-index comparison. -/
theorem tate_tensorIndBot_isZero (A : Rep.{u} ℤ G) (B : Rep.{u} ℤ (⊥ : Subgroup G))
    (n : ℤ) : IsZero (tate (A ⊗ᵣ Rep.ind (⊥ : Subgroup G).subtype B) n) := by
  classical
  exact (tate_tensorCoindBot_isZero A B n).of_iso
    ((tateFunctor G n).mapIso ((Rep.diagonalTensorLeft A).mapIso (Rep.indCoindIso.{u} B)))

/-- The connecting map of the original tensored coinduction sequence. -/
def tensorCoindShiftEquiv (A B : Rep.{u} ℤ G) (n : ℤ) :
    tate (A ⊗ᵣ Rep.coindShiftUp B) n ≃ₗ[ℤ] tate (A ⊗ᵣ B) (n + 1) :=
  tateδEquiv (Rep.tensorLeft_coindShiftSequence_shortExact A B) n
    (tate_tensorCoindBot_isZero A (Rep.res (⊥ : Subgroup G).subtype B) n)
    (tate_tensorCoindBot_isZero A (Rep.res (⊥ : Subgroup G).subtype B) (n + 1))

/-- The connecting map of the original tensored induction sequence. -/
def tensorIndShiftEquiv (A B : Rep.{u} ℤ G) (n : ℤ) :
    tate (A ⊗ᵣ B) n ≃ₗ[ℤ] tate (A ⊗ᵣ Rep.indShiftDown B) (n + 1) :=
  tateδEquiv (Rep.tensorLeft_indShiftSequence_shortExact A B) n
    (tate_tensorIndBot_isZero A (Rep.res (⊥ : Subgroup G).subtype B) n)
    (tate_tensorIndBot_isZero A (Rep.res (⊥ : Subgroup G).subtype B) (n + 1))

/-- The connecting map of a tensor sequence commutes with a change of the
tensor factor and a map of the original short complexes. -/
theorem tateδ_tensor_naturality {A C : Rep.{u} ℤ G}
    {S T : ShortComplex (Rep.{u} ℤ G)} (f : A ⟶ C) (g : S ⟶ T)
    (hS : (S.map (Rep.diagonalTensorLeft A)).ShortExact)
    (hT : (T.map (Rep.diagonalTensorLeft C)).ShortExact)
    (n : ℤ) (x : tate (A ⊗ᵣ S.X₃) n) :
    (tateFunctor G (n + 1)).map (f ⊗ᵣₘ g.τ₁) (tateδ hS n x) =
      tateδ hT n ((tateFunctor G n).map (f ⊗ᵣₘ g.τ₃) x) := by
  let h : S.map (Rep.diagonalTensorLeft A) ⟶ T.map (Rep.diagonalTensorLeft C) :=
    S.mapNatTrans (Rep.diagonalTensorLeftNatTrans f) ≫
      (Rep.diagonalTensorLeft C).mapShortComplex.map g
  have combine {U V : Rep.{u} ℤ G} (j : U ⟶ V) :
      (f ⊗ᵣₘ 𝟙 U) ≫ (𝟙 C ⊗ᵣₘ j) = f ⊗ᵣₘ j := by
    rw [Rep.diagonalTensorMap_comp, Category.comp_id, Category.id_comp]
  have first : h.τ₁ = f ⊗ᵣₘ g.τ₁ := combine g.τ₁
  have last : h.τ₃ = f ⊗ᵣₘ g.τ₃ := combine g.τ₃
  have square := tateδ_naturality hS hT h n
  rw [first, last] at square
  exact ConcreteCategory.congr_hom square x

/-- Naturality of the actual coinduced tensor connecting map in both factors. -/
theorem tensorCoindShiftEquiv_naturality {A B C D : Rep.{u} ℤ G}
    (f : A ⟶ C) (g : B ⟶ D) (n : ℤ) (x : tate (A ⊗ᵣ Rep.coindShiftUp B) n) :
    (tateFunctor G (n + 1)).map (f ⊗ᵣₘ g) (tensorCoindShiftEquiv A B n x) =
      tensorCoindShiftEquiv C D n
        ((tateFunctor G n).map (f ⊗ᵣₘ Rep.coindShiftUpMap g) x) :=
  tateδ_tensor_naturality f (Rep.coindShiftSequenceMap g)
    (Rep.tensorLeft_coindShiftSequence_shortExact A B)
    (Rep.tensorLeft_coindShiftSequence_shortExact C D) n x

/-- Naturality of the actual induced tensor connecting map in both factors. -/
theorem tensorIndShiftEquiv_naturality {A B C D : Rep.{u} ℤ G}
    (f : A ⟶ C) (g : B ⟶ D) (n : ℤ) (x : tate (A ⊗ᵣ B) n) :
    (tateFunctor G (n + 1)).map (f ⊗ᵣₘ Rep.indShiftDownMap g) (tensorIndShiftEquiv A B n x) =
      tensorIndShiftEquiv C D n ((tateFunctor G n).map (f ⊗ᵣₘ g) x) :=
  tateδ_tensor_naturality f (Rep.indShiftSequenceMap g)
    (Rep.tensorLeft_indShiftSequence_shortExact A B)
    (Rep.tensorLeft_indShiftSequence_shortExact C D) n x

/-- The inverse connecting map has the same naturality square. -/
theorem tensorIndShiftEquiv_symm_naturality {A B C D : Rep.{u} ℤ G}
    (f : A ⟶ C) (g : B ⟶ D) (n : ℤ) (x : tate (A ⊗ᵣ Rep.indShiftDown B) (n + 1)) :
    (tateFunctor G n).map (f ⊗ᵣₘ g) ((tensorIndShiftEquiv A B n).symm x) =
      (tensorIndShiftEquiv C D n).symm
        ((tateFunctor G (n + 1)).map (f ⊗ᵣₘ Rep.indShiftDownMap g) x) := by
  apply (tensorIndShiftEquiv C D n).injective
  rw [LinearEquiv.apply_symm_apply, ← tensorIndShiftEquiv_naturality,
    LinearEquiv.apply_symm_apply]

end IntegralGroupCohomology.Universe
