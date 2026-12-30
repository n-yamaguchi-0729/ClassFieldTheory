/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.ChowQuotient
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CurveNorm

/-! # Compatibility of the arithmetic Chow quotient with proper maps and norms -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]
    (q : Y ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (f : X ⟶ Y)

/-- Forget every boundary coordinate, retaining the ordinary Chow class. -/
def toChowZero : Classes p →+ IntegerChowZero p :=
  (chowEquiv p).toAddMonoidHom.comp (QuotientAddGroup.mk' (boundary p))

@[simp]
theorem toChowZero_cycles (d : ZeroCycle X) :
    toChowZero p (cycles p d) = IntegerChowZero.classOf p d := chowEquiv_cycles p d

theorem toChowZero_surjective : Function.Surjective (toChowZero p) :=
  (chowEquiv p).surjective.comp (QuotientAddGroup.mk'_surjective _)

theorem toChowZero_ker : (toChowZero p).ker = boundary p := by
  ext x
  change chowEquiv p (QuotientAddGroup.mk x) = 0 ↔ _
  rw [map_eq_zero_iff _ (chowEquiv p).injective, QuotientAddGroup.eq_zero_iff]

theorem continuous_toChowZero [TopologicalSpace (IntegerChowZero p)] :
    Continuous (toChowZero p) := by
  have := QuotientAddGroup.discreteTopology (isOpen_boundary p)
  exact (continuous_of_discreteTopology (f := chowEquiv p)).comp QuotientAddGroup.continuous_mk

theorem toChowZero_natural [IsProper f] (h : f ≫ q = p)
    (g : Classes p →+ Classes q) (hc : Continuous g)
    (hg : let := q.arithmetic_jacobson
      ∀ d, g (cycles p d) = cycles q (ZeroCycle.push f d)) (a : Classes p) :
    toChowZero q (g a) = IntegerChowZero.push p q f h (toChowZero p a) := by
  have := q.arithmetic_jacobson
  let _ : TopologicalSpace (IntegerChowZero p) := ⊥
  let _ : TopologicalSpace (IntegerChowZero q) := ⊥
  have : DiscreteTopology (IntegerChowZero p) := ⟨rfl⟩
  have : DiscreteTopology (IntegerChowZero q) := ⟨rfl⟩
  have he : (toChowZero q).comp g = (IntegerChowZero.push p q f h).comp (toChowZero p) := by
    apply continuous_hom_ext p ((continuous_toChowZero q).comp hc)
      ((continuous_of_discreteTopology (f := IntegerChowZero.push p q f h)).comp
        (continuous_toChowZero p))
    intro x
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hg, toChowZero_cycles,
      toChowZero_cycles]
    exact (IntegerChowZero.push_classOf p q f h _).symm
  exact DFunLike.congr_fun he a

theorem toChowZero_mapClasses [IsProper f] (h : f ≫ q = p) (a : Classes p) :
    toChowZero q (mapClasses p q f a) = IntegerChowZero.push p q f h (toChowZero p a) :=
  toChowZero_natural p q f h _ (continuous_mapClasses p q f) (mapClasses_cycles p q f) a

theorem toChowZero_push [IsFinite f] (h : f ≫ q = p) (a : Classes p) :
    toChowZero q (push p q f a) = IntegerChowZero.push p q f h (toChowZero p a) :=
  toChowZero_natural p q f h _ (continuous_push p q f) (push_cycles p q f) a

/-- Chow norm, using the proper pushforward on rational equivalence. -/
abbrev chowNorm (W : FiniteEtale X) : AddSubgroup (IntegerChowZero p) :=
  (IntegerChowZero.push (W.hom ≫ p) p W.hom rfl).range

theorem isOpen_chow_comap (N : AddSubgroup (IntegerChowZero p)) :
    IsOpen (N.comap (toChowZero p) : Set (Classes p)) := by
  apply AddSubgroup.isOpen_mono _ (isOpen_boundary p)
  rw [← toChowZero_ker]
  intro a ha
  exact AddSubgroup.mem_comap.mpr ((AddMonoidHom.mem_ker.mp ha).symm ▸ N.zero_mem)

variable (N₀ : AddSubgroup (IntegerChowZero p))

/-- A subgroup of the Chow group defines the same quotient on Wiesend classes. -/
def chowQuotientEquiv : (Classes p ⧸ N₀.comap (toChowZero p)) ≃+ IntegerChowZero p ⧸ N₀ :=
  QuotientAddGroup.liftEquiv _ (φ := (QuotientAddGroup.mk' N₀).comp (toChowZero p))
    ((QuotientAddGroup.mk'_surjective _).comp (toChowZero_surjective p))
    (by
      ext a
      exact (QuotientAddGroup.eq_zero_iff (N := N₀) (toChowZero p a)).symm)

@[simp]
theorem chowQuotientEquiv_apply (a : Classes p) :
    chowQuotientEquiv p N₀ (QuotientAddGroup.mk a) =
      QuotientAddGroup.mk' N₀ (toChowZero p a) := rfl

variable (W : FiniteEtale X)

local notation "N" => AddMonoidHom.range (IntegerChowZero.push (W.hom ≫ p) p W.hom rfl)

theorem toChowZero_norm : (normSubgroup p W).map (toChowZero p) = N := by
  ext b
  constructor
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    exact ⟨toChowZero (W.hom ≫ p) a, (toChowZero_push _ p W.hom rfl a).symm⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨c, rfl⟩ := toChowZero_surjective (W.hom ≫ p) a
    exact ⟨_, ⟨c, rfl⟩, toChowZero_push _ p W.hom rfl c⟩

theorem toChowZero_comap_norm :
    (N).comap (toChowZero p) = normSubgroup p W ⊔ boundary p := by
  rw [← toChowZero_norm p W, AddSubgroup.comap_map_eq, toChowZero_ker]

/-- Norm cokernels coincide once all boundary factors have been removed. -/
def chowNormEquiv :
    (Classes p ⧸ (normSubgroup p W ⊔ boundary p)) ≃+ IntegerChowZero p ⧸ N :=
  let b := (QuotientAddGroup.mk' N).comp (toChowZero p)
  have hs : Function.Surjective b :=
    (QuotientAddGroup.mk'_surjective _).comp (toChowZero_surjective p)
  have hk : b.ker = normSubgroup p W ⊔ boundary p := by
    rw [← toChowZero_comap_norm]
    ext a
    exact QuotientAddGroup.eq_zero_iff _
  (QuotientAddGroup.quotientAddEquivOfEq hk.symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective _ hs)

@[simp]
theorem chowNormEquiv_mk (a : Classes p) :
    chowNormEquiv p W (QuotientAddGroup.mk a) = QuotientAddGroup.mk (toChowZero p a) := rfl

@[simp]
theorem chowNormEquiv_symm_classOf (d : ZeroCycle X) :
    (chowNormEquiv p W).symm (QuotientAddGroup.mk (IntegerChowZero.classOf p d)) =
      QuotientAddGroup.mk (cycles p d) := by
  rw [AddEquiv.symm_apply_eq, chowNormEquiv_mk, toChowZero_cycles]

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
