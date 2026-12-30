/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Presentation

/-! # Restricting the curve summands in a Wiesend presentation

The original algebraic relations already lie in the smaller direct sum.
They therefore give the exact kernel of the restricted presentation,
even when they do not form a closed subgroup. -/

@[expose] public section

noncomputable section

open Topology ProCGroups.Abelian

namespace HigherDimensionalClassFieldTheory.Wiesend.Presentation

attribute [local instance] sumSpace sumGroup

variable {ι : Type*} [DecidableEq ι] {P : ι → Type*}
    {D : Type*} [AddCommGroup D] {G : ι → Type*} [∀ i, AddCommGroup (G i)]
    (a : ∀ i, P i → G i) (b : ∀ i, P i → D)
    (S : ∀ i, AddSubgroup (G i)) (ha : ∀ i x, a i x ∈ S i)

/-- Branch values in a family of subgroups containing them. -/
def restrictedBranch (ha : ∀ i x, a i x ∈ S i) (i : ι) (x : P i) : S i :=
  ⟨a i x, ha i x⟩

/-- Inclusion on the groups of generators. -/
def includeTerms (D : Type*) [AddCommGroup D] :
    (D × DirectSum ι (fun i => ↥(S i))) →+ D × DirectSum ι G :=
  (AddMonoidHom.id D).prodMap (DirectSum.map fun i => (S i).subtype)

theorem map_relations :
    (relations (restrictedBranch a S ha) b).map (includeTerms S D) = relations a b := by
  unfold relations
  rw [AddMonoidHom.map_closure, ← Set.range_comp]
  apply congrArg AddSubgroup.closure
  apply congrArg Set.range
  funext x
  change (b x.1 x.2, DirectSum.map (fun i => (S i).subtype)
    (-DirectSum.of (fun i => ↥(S i)) x.1 (restrictedBranch a S ha x.1 x.2))) = _
  rw [map_neg, DirectSum.map_of]
  rfl

theorem comap_relations :
    (relations a b).comap (includeTerms S D) = relations (restrictedBranch a S ha) b := by
  rw [← map_relations a b S ha]
  apply AddSubgroup.comap_map_eq_self_of_injective
  have hs := (DirectSum.map_injective (fun i => (S i).subtype)).mpr
    (fun _ => Subtype.val_injective)
  intro x y he
  have hf := congrArg Prod.fst he
  have hg := congrArg Prod.snd he
  exact Prod.ext hf (hs hg)

/-- The natural map keeping cycles unchanged and including each subgroup. -/
def inclusion (ha : ∀ i x, a i x ∈ S i) :
    Classes (restrictedBranch a S ha) b →+ Classes a b :=
  QuotientAddGroup.map _ _ (includeTerms S D) (comap_relations a b S ha).ge

theorem inclusion_injective : Function.Injective (inclusion a b S ha) := by
  apply (AddMonoidHom.ker_eq_bot_iff _).mp
  apply le_bot_iff.mp
  intro x hx
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (relations (restrictedBranch a S ha) b) x
  apply (QuotientAddGroup.eq_zero_iff y).mpr
  rw [← comap_relations a b S ha]
  exact (QuotientAddGroup.eq_zero_iff (N := relations a b) (includeTerms S D y)).mp hx

@[simp]
theorem inclusion_cycles (d : D) :
    inclusion a b S ha (cycles (restrictedBranch a S ha) b d) = cycles a b d := by
  change QuotientAddGroup.mk' _ (d, DirectSum.map (fun i => (S i).subtype) 0) =
    QuotientAddGroup.mk' (relations a b) (d, 0)
  rw [map_zero]

@[simp]
theorem inclusion_curve (i : ι) (x : S i) :
    inclusion a b S ha (curve (restrictedBranch a S ha) b i x) = curve a b i x := by
  change QuotientAddGroup.mk' (relations a b)
    (0, DirectSum.map (fun i => (S i).subtype) (DirectSum.of (fun i => ↥(S i)) i x)) = _
  rw [DirectSum.map_of]
  rfl

variable [TopologicalSpace D] [DiscreteTopology D]
    [∀ i, TopologicalSpace (G i)]

theorem continuous_inclusion : Continuous (inclusion a b S ha) := by
  let f := cycles a b
  let g (i : ι) := (curve a b i).comp (S i).subtype
  have h (i : ι) (x : P i) : g i (restrictedBranch a S ha i x) = f (b i x) :=
    curve_point a b i x
  have he : inclusion a b S ha = lift (restrictedBranch a S ha) b f g h := by
    apply hom_ext (restrictedBranch a S ha) b
    · intro d
      rw [inclusion_cycles, lift_cycles]
    · intro i x
      rw [inclusion_curve, lift_curve]
      rfl
  rw [he]
  exact continuous_lift _ _ f g h fun i => (continuous_curve a b i).comp continuous_subtypeVal

end HigherDimensionalClassFieldTheory.Wiesend.Presentation
