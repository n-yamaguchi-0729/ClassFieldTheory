/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBranchLift
public import Nyll.SchemeTheory.Nisnevich.MilnorBranchComponent
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.Basic
public import StacksFrontier.AlgebraicGeometry.NagataNormalization.FiniteType
import Nyll.SchemeTheory.Morphisms.NoetherianFiniteType

/-! # Finite normalized point closures and their universal property

An arbitrary finite normalization suffices, so the construction is
compatible with a curve coming from a compactification of its open part.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing Additive

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X Y : Scheme.{u}}

open Stacks.Chow

attribute [local instance] isIntegral_integralComponentAt

/-- A finite normalization of the reduced closure of a point. -/
structure NormalizedComponent (p : X) where
  /-- The normal model. -/
  scheme : Scheme.{u}
  /-- The map to the point closure. -/
  projection : scheme ⟶ (integralComponentAt p).subscheme
  /-- The model is integral. -/
  integral : IsIntegral scheme
  /-- The model is normal. -/
  normal : IsNormal scheme
  /-- The map is finite. -/
  finite : IsFinite projection
  /-- The map is birational. -/
  birational : IsBirational projection

namespace NormalizedComponent

attribute [instance] integral normal finite

variable {p : X} {q : Y}

/-- The canonical model over a Nagata scheme. -/
def ofNagata (h : IsNagataScheme X) (p : X) : NormalizedComponent p :=
  let V := (integralComponentAt p).subscheme
  let hV : IsNagataScheme V :=
    isNagataScheme_of_locallyOfFiniteType (integralComponentAt p).subschemeι h
  let c := Stacks.AlgebraicGeometry.Normalization.finite_irreducibleComponents_of_isNagataScheme
    V hV
  ⟨V.normalizationScheme c, V.normalization c, Scheme.isIntegral_normalizationScheme V c,
    Scheme.isNormal_normalizationScheme V c, Scheme.isFinite_normalization hV c,
    Scheme.isBirational_normalization V c⟩

variable (A : NormalizedComponent p)

/-- The finite map to the ambient scheme. -/
def inclusion : A.scheme ⟶ X := A.projection ≫ (integralComponentAt p).subschemeι

instance : IsFinite A.inclusion := by unfold inclusion; infer_instance

instance [IsLocallyNoetherian X] : IsLocallyNoetherian A.scheme :=
  LocallyOfFiniteType.isLocallyNoetherian A.inclusion

instance [IsNoetherian X] : IsNoetherian A.scheme :=
  LocallyOfFiniteType.isNoetherian A.inclusion

theorem generic : A.inclusion (genericPoint A.scheme) = p := by
  rw [inclusion, Scheme.Hom.comp_apply,
    A.projection.map_genericPoint_of_denseRange A.birational.isDominant.denseRange]
  exact genericPointOf_integralComponentAt p

variable [IsIntegral Y] [IsNormal Y] (w : Y ⟶ X) (hw : w (genericPoint Y) = p)

include hw in
theorem existsUnique_lift : ∃! l : Y ⟶ A.scheme, l ≫ A.inclusion = w := by
  obtain ⟨a, ha⟩ : ∃ a : Y ⟶ (integralComponentAt p).subscheme,
      a ≫ (integralComponentAt p).subschemeι = w := by
    refine (IdealSheafData.exists_lift_subschemeι_iff_range_subset_support _ _).mpr ?_
    rintro _ ⟨y, rfl⟩
    rw [coe_support_integralComponentAt]
    exact specializes_iff_mem_closure.mp
      ((specializes_of_eq hw.symm).trans ((genericPoint_specializes y).map w.continuous))
  have hd : DenseRange a := by
    apply a.denseRange_iff_map_genericPoint_eq.mpr
    apply (integralComponentAt p).subschemeι.isClosedEmbedding.injective
    rw [← Scheme.Hom.comp_apply, ha, hw]
    exact (genericPointOf_integralComponentAt p).symm
  obtain ⟨l, hl, hu⟩ := existsUnique_lift_finite_birational A.projection A.birational a hd
  refine ⟨l, (Category.assoc _ _ _).symm.trans ?_, fun k hk => hu k ?_⟩
  · exact (congrArg (fun z => z ≫ (integralComponentAt p).subschemeι) hl).trans ha
  · exact (cancel_mono (integralComponentAt p).subschemeι).mp
      ((Category.assoc _ _ _).trans (hk.trans ha.symm))

/-- Lift a dominant map into the closure of a point to its normalization. -/
def lift : Y ⟶ A.scheme := (A.existsUnique_lift w hw).choose

theorem lift_inclusion : A.lift w hw ≫ A.inclusion = w :=
  (A.existsUnique_lift w hw).choose_spec.1

theorem lift_unique (k : Y ⟶ A.scheme) (hk : k ≫ A.inclusion = w) : k = A.lift w hw :=
  (A.existsUnique_lift w hw).choose_spec.2 k hk

theorem lift_dense : DenseRange (A.lift w hw) := by
  apply Scheme.Hom.denseRange_iff_map_genericPoint_eq _ |>.mpr
  apply A.projection.eq_genericPoint_of_map_genericPoint
  apply (integralComponentAt p).subschemeι.isClosedEmbedding.injective
  change (A.lift w hw ≫ A.inclusion) (genericPoint Y) = _
  rw [lift_inclusion, hw]
  exact (genericPointOf_integralComponentAt p).symm

end NormalizedComponent

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
