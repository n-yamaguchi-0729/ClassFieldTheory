/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.ProperClasses
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Norm
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.CycleMap
public import Nyll.ClassFieldTheory.HigherDimensional.Existence

/-! # Comparison with the Chow presentation of Kato–Saito

The changes of presentation below work for all proper schemes over a
finite field. In particular a proof or a norm representative can be
transported in either direction without choosing a zero-cycle.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p]

@[simp]
theorem properEquiv_symm_classOf (d : ZeroCycle X) :
    (properEquiv p).symm (ChowZero.classOf p d) = cycles p d :=
  (properEquiv p).symm_apply_eq.mpr (properEquiv_cycles p d).symm

@[simp]
theorem degree_properEquiv_symm (a : ChowZero p) :
    degree p ((properEquiv p).symm a) = ChowZero.degree p a := by
  rw [← properEquiv_degree, AddEquiv.apply_symm_apply]

@[simp]
theorem reciprocity_properEquiv_symm [IsIntegral X] (z : Spec (.of Ω) ⟶ X) (a : ChowZero p) :
    reciprocity p z ((properEquiv p).symm a) =
      HigherDimensionalClassFieldTheory.reciprocity p z a := by
  rw [← properEquiv_reciprocity, AddEquiv.apply_symm_apply]

/-- The integral degree kernels, before completing any groups. -/
def properDegreeZeroEquiv : (degree p).ker ≃+ (ChowZero.degree p).ker where
  toFun a := ⟨properEquiv p a.val, (properEquiv_degree p a.val).trans a.property⟩
  invFun b := ⟨(properEquiv p).symm b.val, (degree_properEquiv_symm p b.val).trans b.property⟩
  left_inv a := Subtype.ext ((properEquiv p).symm_apply_apply a.val)
  right_inv b := Subtype.ext ((properEquiv p).apply_symm_apply b.val)
  map_add' a b := Subtype.ext (map_add (properEquiv p) a.val b.val)

@[simp]
theorem properDegreeZeroEquiv_val (a : (degree p).ker) :
    (properDegreeZeroEquiv p a).val = properEquiv p a.val := rfl

@[simp]
theorem properDegreeZeroEquiv_symm_val (a : (ChowZero.degree p).ker) :
    ((properDegreeZeroEquiv p).symm a).val = (properEquiv p).symm a.val := rfl

section Push

variable (q : Y ⟶ Spec (.of k)) [IsProper q] (f : X ⟶ Y) (hf : f ≫ q = p)

theorem properEquiv_mapClasses [IsProper f] (a : Classes p) :
    properEquiv q (mapClasses p q f hf a) = ChowZero.push p q f hf (properEquiv p a) := by
  have := LocallyOfFiniteType.jacobsonSpace q
  obtain ⟨d, rfl⟩ := cycles_surjective p a
  rw [mapClasses_cycles, properEquiv_cycles, properEquiv_cycles, ChowZero.push_classOf]

theorem properEquiv_symm_push [IsProper f] (a : ChowZero p) :
    (properEquiv q).symm (ChowZero.push p q f hf a) =
      mapClasses p q f hf ((properEquiv p).symm a) := by
  rw [AddEquiv.symm_apply_eq, properEquiv_mapClasses, AddEquiv.apply_symm_apply]

theorem properEquiv_push [IsFinite f] (a : Classes p) :
    properEquiv q (push p q f hf a) = ChowZero.push p q f hf (properEquiv p a) := by
  have := LocallyOfFiniteType.jacobsonSpace q
  obtain ⟨d, rfl⟩ := cycles_surjective p a
  rw [push_cycles, properEquiv_cycles, properEquiv_cycles, ChowZero.push_classOf]

end Push

variable (W : FiniteEtale X)

local notation "N" => HigherDimensionalClassFieldTheory.normSubgroup p W

/-- The norm groups agree for every cover, without connectedness or
a Galois condition. -/
theorem properEquiv_norm : (normSubgroup p W).map (properEquiv p).toAddMonoidHom = N := by
  ext b
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨_, (properEquiv_push (W.hom ≫ p) p W.hom rfl a).symm⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨c, rfl⟩ := (properEquiv (W.hom ≫ p)).surjective a
    exact ⟨_, ⟨c, rfl⟩, properEquiv_push (W.hom ≫ p) p W.hom rfl c⟩

theorem properEquiv_mem_norm_iff (a : Classes p) :
    properEquiv p a ∈ N ↔ a ∈ normSubgroup p W := by
  rw [← properEquiv_norm]
  exact ⟨by rintro ⟨b, hb, he⟩; exact (properEquiv p).injective he ▸ hb,
    fun h => ⟨_, h, rfl⟩⟩

/-- The two norm quotients and their actual quotient projections. -/
def properNormEquiv : (Classes p ⧸ normSubgroup p W) ≃+ (ChowZero p ⧸ N) :=
  QuotientAddGroup.congr _ _ (properEquiv p) (properEquiv_norm p W)

@[simp]
theorem properNormEquiv_mk (a : Classes p) :
    properNormEquiv p W (QuotientAddGroup.mk a) =
      QuotientAddGroup.mk (properEquiv p a) := rfl

@[simp]
theorem properNormEquiv_symm_mk (a : ChowZero p) :
    (properNormEquiv p W).symm (QuotientAddGroup.mk a) =
      QuotientAddGroup.mk ((properEquiv p).symm a) := rfl

end HigherDimensionalClassFieldTheory.Wiesend
