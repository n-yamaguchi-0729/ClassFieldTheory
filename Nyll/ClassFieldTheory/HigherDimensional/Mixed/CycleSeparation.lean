/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.CycleFamily
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.HenselianReciprocity

/-! # An exact criterion for recovery from discrete cycle quotients -/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory TopologicalSpace AlgebraicGeometry
open scoped NumberField

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

open ProCGroups.Abelian

attribute [local instance] sumSpace sumGroup curveDecidable cycleSpace cycleDiscrete

open AlgebraicGeometry.FiniteEtale ProCGroups.InverseSystems

attribute [local instance] instAddCommGroupAddInverseLimit

variable {X : Scheme.{u}} (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p]

variable {J : Type v} [Preorder J] (S : InverseSystem.{v, w} (I := J))
    [∀ i, AddCommGroup (S.X i)] [IsAddGroupSystem S]

namespace CycleFamily

variable {p S} (q : CycleFamily p S) [∀ i, DiscreteTopology (S.X i)]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] [IsIntegral X]
    {z : Spec (.of Ω) ⟶ X} (h : ArithmeticSequence p z)

local notation "Π" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "B" => Additive Π
local notation "ρ" => reciprocity p z

/-- Every open condition on idèle classes is already detected by
some stage, when restricted to zero cycles. -/
def Cofinal (q : CycleFamily p S) : Prop :=
  ∀ U : OpenAddSubgroup (Classes p), ∃ i, (q.map i).ker ≤ U.toAddSubgroup.comap (cycles p)

omit [IsAddGroupSystem S] in
include h in
theorem separates_of_cofinal (hc : q.Cofinal) (b : B)
    (hb : ∀ i, h.ofCycles (q.map i) (q.respects i) b = 0) : b = 0 := by
  obtain ⟨a, rfl⟩ := h.surjective b
  change a ∈ (ρ).ker
  rw [h.kernel, component_eq_iInf, AddSubgroup.mem_iInf]
  intro U
  obtain ⟨i, hi⟩ := hc U
  let g := h.ofCycles (q.map i) (q.respects i)
  let t := g.toAddMonoidHom.comp ρ
  have ht : Continuous t := g.continuous.comp (continuous_reciprocity p z)
  let V : OpenAddSubgroup (Classes p) :=
    ⟨t.ker, (isOpen_discrete {0}).preimage ht⟩
  have hv : V ≤ U := by
    apply (comap_le_iff_of_dense (cycles p) continuous_of_discreteTopology (cycles_dense p) V U).mp
    intro d hd
    change g (ρ (cycles p d)) = 0 at hd
    rw [reciprocity_cycles] at hd
    change h.ofCycles (q.map i) (q.respects i) (artin p z d) = 0 at hd
    rw [ArithmeticSequence.ofCycles_artin] at hd
    exact hi hd
  exact hv (show a ∈ V from hb i)

include h in
theorem injective_of_cofinal (hc : q.Cofinal) : Function.Injective (q.fromGalois h) :=
  (S.injective_addGroupLift_iff _ (q.compatible_ofCycles h)).mpr (q.separates_of_cofinal h hc)

variable [Nonempty J] [IsDirectedOrder J]

include h in
theorem cofinal_of_injective (hi : Function.Injective (q.fromGalois h)) :
    q.Cofinal := by
  have : CompactSpace B := inferInstanceAs (CompactSpace Π)
  have : T2Space S.inverseLimit := S.t2Space_inverseLimit
  have he : Topology.IsEmbedding (q.fromGalois h) :=
    (Continuous.isClosedEmbedding (q.fromGalois h).continuous hi).isEmbedding
  intro U
  let V := h.reciprocityOpenEquiv.symm U
  obtain ⟨W, ho, hw⟩ := he.isInducing.isOpen_iff.mp V.isOpen
  have h0 : q.fromGalois h 0 ∈ W := show (0 : B) ∈ q.fromGalois h ⁻¹' W by
    rw [hw]
    exact V.zero_mem
  obtain ⟨i, T, -, ht, hs⟩ := S.exists_projection_preimage_subset directed_id ho h0
  refine ⟨i, fun d hd => ?_⟩
  have hv : artin p z d ∈ V := by
    change artin p z d ∈ (V : Set B)
    rw [← hw]
    apply hs
    rw [Set.mem_preimage, projection_fromGalois_artin, show q.map i d = 0 from hd]
    rw [projection_fromGalois, map_zero] at ht
    exact ht
  change cycles p d ∈ U
  rw [← h.reciprocityOpenEquiv.apply_symm_apply U]
  change ρ (cycles p d) ∈ V
  rwa [reciprocity_cycles]

theorem injective_iff_cofinal : Function.Injective (q.fromGalois h) ↔ q.Cofinal :=
  ⟨q.cofinal_of_injective h, q.injective_of_cofinal h⟩

end CycleFamily

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
