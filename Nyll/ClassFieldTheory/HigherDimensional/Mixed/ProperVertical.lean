/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ChowDetection
public import Nyll.SchemeTheory.Cycles.Zero.IntegerReduction
public import Nyll.SchemeTheory.Morphisms.IntegralBoundary
import StacksFrontier.AlgebraicGeometry.Chow.GysinConstruction.IntegralComponent

/-! # A nonzero integral character forces properness over a finite field -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open Stacks.Chow

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

/-- The reduced scheme is proper over the residue field of a closed
prime. We keep the factorization through the prime as part of the statement. -/
def ProperVertical : Prop :=
  ∃ (v : closedPoints (Spec (.of (ULift.{u} ℤ)))) (c : X.reduction ⟶ Spec (.of (PrimeField v))),
    IsProper c ∧ c ≫ primeMap v = X.reductionι ≫ p

variable [ConnectedSpace X] (g : IntegerChowZero p →+ ℤ)

theorem intHom_zero_of_nonproper (hn : ¬ IsProper p) : g = 0 := by
  obtain ⟨Y, q, j, _, _, _, _, x, hx⟩ := p.exists_dense_boundary hn
  have : PreconnectedSpace Y := j.denseRange.preconnectedSpace j.continuous
  let r := IntegerChowZero.restrict q p j
  have he : g.comp r = 0 := intHom_zero_of_point q (g.comp r) x (by
    unfold r
    rw [AddMonoidHom.comp_apply, IntegerChowZero.restrict_point_eq_zero q p j x hx, map_zero])
  apply AddMonoidHom.ext
  intro a
  obtain ⟨b, rfl⟩ := IntegerChowZero.restrict_surjective q p j a
  exact DFunLike.congr_fun he b

theorem closed_image_of_intHom_ne_zero (hg : g ≠ 0) (z : X) :
    IsClosed ({p z} : Set (Spec (.of (ULift.{u} ℤ)))) := by
  by_contra hn
  let V := integralComponentAt z
  have : IsIntegral V.subscheme := isIntegral_integralComponentAt z
  have := dominant_of_nonclosed_integer_image (V.subschemeι ≫ p) (genericPoint V.subscheme)
    (by rw [Scheme.Hom.comp_apply, show V.subschemeι (genericPoint V.subscheme) = z from
      genericPointOf_integralComponentAt z]; exact hn)
  have := (V.subschemeι ≫ p).arithmetic_jacobson
  have := p.arithmetic_jacobson
  obtain ⟨y, -, hy⟩ := nonempty_inter_closedPoints (Z := (Set.univ : Set V.subscheme))
    Set.univ_nonempty isClosed_univ.isLocallyClosed
  let x : closedPoints V.subscheme := ⟨y, hy⟩
  have he := intHom_zero_horizontal (V.subschemeι ≫ p)
    (g.comp (IntegerChowZero.push (V.subschemeι ≫ p) p V.subschemeι rfl))
  exact hg (intHom_zero_of_point p g (V.subschemeι.onClosedPoints x)
    ((intHom_push_point_iff p V.subschemeι g x).mp (DFunLike.congr_fun he _)))

theorem exists_single_prime_of_intHom_ne_zero (hg : g ≠ 0) :
    ∃ v : closedPoints (Spec (.of (ULift.{u} ℤ))), ∀ x : X, p x = v.val := by
  have := p.arithmetic_noetherian
  have := p.arithmetic_jacobson
  have hc := closed_image_of_intHom_ne_zero p g hg
  obtain ⟨a, -, ha⟩ := nonempty_inter_closedPoints (Z := (Set.univ : Set X))
    Set.univ_nonempty isClosed_univ.isLocallyClosed
  have he : closedPoints X ⊆ p ⁻¹' {p a} := by
    intro x hx
    refine closedPoints_induction_of_preconnected (P := fun b => p b.val = p a)
      ⟨a, ha⟩ rfl ?_ ⟨x, hx⟩
    intro W hW b c hb hc' h
    have hw := hW.1.isGenericPoint_genericPoint (isClosed_of_mem_irreducibleComponents W hW)
    have hm {x : X} (h : x ∈ W) : p x = p hW.1.genericPoint :=
      ((hw.specializes h).map p.continuous).mem_closed (hc _) rfl
    exact (hm hc').trans ((hm hb).symm.trans h)
  have he' := closure_minimal he ((hc a).preimage p.continuous)
  rw [closure_closedPoints] at he'
  exact ⟨⟨p a, hc a⟩, fun x => he' (Set.mem_univ x)⟩

/-- Necessity of both geometric conditions for a free part to survive. -/
theorem properVertical_of_intHom_ne_zero (hg : g ≠ 0) : ProperVertical p := by
  have : IsProper p := by
    by_contra hn
    exact hg (intHom_zero_of_nonproper p g hn)
  obtain ⟨v, hv⟩ := exists_single_prime_of_intHom_ne_zero p g hg
  let f := X.reductionι ≫ p
  have hl : (primeMap v).ker ≤ f.ker := by
    apply Scheme.IdealSheafData.le_ker_of_range_subset_support
    apply Set.Subset.trans _ (primeMap v).range_subset_ker_support
    have he : Set.range (primeMap v) = {v.val} := Scheme.range_fromSpecResidueField _
    rw [he]
    rintro _ ⟨x, rfl⟩
    exact hv _
  let c := IsClosedImmersion.lift (primeMap v) f hl
  have he : c ≫ primeMap v = f := IsClosedImmersion.lift_fac _ _ _
  have : IsProper (c ≫ primeMap v) := by rw [he]; unfold f; infer_instance
  exact ⟨v, c, IsProper.of_comp c (primeMap v), he⟩

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
