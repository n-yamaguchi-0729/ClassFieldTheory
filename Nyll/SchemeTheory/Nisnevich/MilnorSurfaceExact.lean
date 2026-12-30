/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceReduction
public import Mathlib.Algebra.Exact.Basic

/-! # Exactness of the last two Gersten differentials on a regular local surface

The tame residues in degree two are exactly the finitely supported
families of rational functions of total order zero. Consequently the
cycle map identifies their cokernel with the integers, with an explicit
inverse given by any regular flag.
-/

@[expose] public section

noncomputable section

universe u v

open Stacks.Chow

namespace AlgebraicGeometry.RingMilnor.Surface

/-- Compatibility of the underlying direct sum's addition with commuting addition. -/
instance residuesAddCommutative {R : Type u} [CommRing R] : IsAddCommutative (Residues R) :=
  ⟨⟨fun a b => add_comm a b⟩⟩

/-- The commutative group structure on quotients of the divisor summands. -/
instance residuesQuotient {R : Type u} [CommRing R] (H : AddSubgroup (Residues R)) :
    AddCommGroup (Residues R ⧸ H) :=
  @QuotientAddGroup.Quotient.addCommGroup (Residues R) _ H

section Factorial

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R]
    [UniqueFactorizationMonoid R] (f : ParameterFlag R) (hdim : ringKrullDim R = 2)

/-- A homomorphism annihilating all tame residues factors through total order. -/
theorem ParameterFlag.hom_factor {A : Type v} [AddCommGroup A] (φ : Residues R →+ A)
    (hφ : φ.comp (residues R) = 0) :
    φ = ((zmultiplesHom _ (φ f.generator)).comp (cycle hdim)) := by
  apply sub_eq_zero.mp
  apply f.hom_eq_zero hdim
  · apply AddMonoidHom.ext
    intro x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
      cycle_residues, map_zero, sub_zero]
    exact DFunLike.congr_fun hφ x
  · rw [AddMonoidHom.sub_apply, AddMonoidHom.comp_apply, f.cycle_generator,
      zmultiplesHom_apply, one_zsmul, sub_self]

/-- Every family differs from an explicit multiple of the regular flag
by the residues of a single class in degree two. -/
theorem ParameterFlag.exists_residues_sub (z : Residues R) :
    ∃ a : K (FractionRing R) 2, residues R a = z - f.splitting (cycle hdim z) := by
  let q := QuotientAddGroup.mk' (residues R).range
  have hq : q.comp (residues R) = 0 := by
    apply AddMonoidHom.ext
    intro a
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨a, rfl⟩
  apply (QuotientAddGroup.eq_zero_iff (N := (residues R).range) _).mp
  change q (z - _) = 0
  rw [map_sub, sub_eq_zero, splitting, zmultiplesHom_apply, map_zsmul]
  exact DFunLike.congr_fun (f.hom_factor hdim q hq) z

include f in
theorem ParameterFlag.exact : Function.Exact (residues R) (cycle hdim) := by
  intro z
  constructor
  · intro hz
    obtain ⟨a, ha⟩ := f.exists_residues_sub hdim z
    rw [hz, map_zero, sub_zero] at ha
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩
    exact cycle_residues hdim a

end Factorial

section Regular

attribute [local instance] IsRegularLocalRing.isDomain
attribute [local instance] IsRegularLocalRing.uniqueFactorizationMonoid

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] (hdim : ringKrullDim R = 2)

/-- Middle exactness for any regular local ring of dimension two. -/
theorem exact_residues_cycle : Function.Exact (residues R) (cycle hdim) :=
  (nonempty_parameterFlag hdim).some.exact hdim

theorem residues_range_eq_cycle_ker : (residues R).range = (cycle hdim).ker :=
  SetLike.ext fun z => (exact_residues_cycle hdim z).symm

/-- The closed point freely generates the cokernel of the Milnor residues. -/
def cycleEquiv : (Residues R ⧸ (residues R).range) ≃+ ℤ :=
  QuotientAddGroup.liftEquiv _ (cycle_surjective hdim) (residues_range_eq_cycle_ker hdim)

@[simp]
theorem cycleEquiv_mk (z : Residues R) :
    cycleEquiv hdim (QuotientAddGroup.mk z) = cycle hdim z := rfl

/-- Every regular flag gives the same inverse in the cokernel. -/
theorem cycleEquiv_symm (f : ParameterFlag R) (n : ℤ) :
    (cycleEquiv hdim).symm n = QuotientAddGroup.mk (f.splitting n) := by
  apply (cycleEquiv hdim).injective
  rw [AddEquiv.apply_symm_apply, cycleEquiv_mk, f.cycle_splitting]

end Regular

end AlgebraicGeometry.RingMilnor.Surface
