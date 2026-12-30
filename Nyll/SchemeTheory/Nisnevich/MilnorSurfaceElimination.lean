/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Algebra.Group.Prod

/-! # Removing the boundary coordinates in a quotient by diagonal relations

When the first projection of a relation map is surjective, every class
has a representative with zero first coordinate. The remaining relations
are exactly the second components of relations in the first kernel.
-/

@[expose] public section

noncomputable section

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : A →+ C)

/-- Put zero in the first factor and take the class modulo the simultaneous relations. -/
def interiorClass : C →+ (B × C) ⧸ (f.prod g).range :=
  (QuotientAddGroup.mk' (f.prod g).range).comp (AddMonoidHom.inr B C)

theorem interiorClass_eq_zero_iff (c : C) :
    interiorClass f g c = 0 ↔ ∃ a : A, f a = 0 ∧ g a = c := by
  change QuotientAddGroup.mk ((0 : B), c) = _ ↔ _
  rw [QuotientAddGroup.eq_zero_iff, AddMonoidHom.mem_range]
  exact exists_congr fun _ => Prod.ext_iff

theorem interiorClass_ker : (interiorClass f g).ker = f.ker.map g := by
  apply SetLike.ext
  intro c
  rw [AddMonoidHom.mem_ker, interiorClass_eq_zero_iff]
  rfl

theorem interiorClass_sub (a : A) (c : C) :
    interiorClass f g (c - g a) = QuotientAddGroup.mk (f a, c) := by
  symm
  apply QuotientAddGroup.eq_iff_sub_mem.mpr
  refine ⟨a, ?_⟩
  change (f a, g a) = (f a, c) - (0, c - g a)
  rw [Prod.mk_sub_mk, sub_zero, sub_sub_cancel]

theorem interiorClass_surjective (hf : Function.Surjective f) :
    Function.Surjective (interiorClass f g) := by
  intro z
  obtain ⟨⟨b, c⟩, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨a, rfl⟩ := hf b
  exact ⟨c - g a, interiorClass_sub f g a c⟩

/-- The presentation on the second factor after eliminating the first. -/
def eliminateBoundaryEquiv (hf : Function.Surjective f) :
    (C ⧸ f.ker.map g) ≃+ (B × C) ⧸ (f.prod g).range :=
  QuotientAddGroup.liftEquiv _ (interiorClass_surjective f g hf) (interiorClass_ker f g).symm

@[simp]
theorem eliminateBoundaryEquiv_mk (hf : Function.Surjective f) (c : C) :
    eliminateBoundaryEquiv f g hf (QuotientAddGroup.mk c) = QuotientAddGroup.mk (0, c) := rfl

theorem eliminateBoundaryEquiv_symm_mk (hf : Function.Surjective f) (a : A) (c : C) :
    (eliminateBoundaryEquiv f g hf).symm (QuotientAddGroup.mk (f a, c)) =
      QuotientAddGroup.mk (c - g a) := by
  exact (eliminateBoundaryEquiv f g hf).symm_apply_eq.mpr (interiorClass_sub f g a c).symm

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
