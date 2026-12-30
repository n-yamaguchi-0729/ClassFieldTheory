/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import StacksFrontier.AlgebraicGeometry.Variety.Bertini.VanishingLinearSystem
public import StacksFrontier.AlgebraicGeometry.Divisors.ZeroSchemeFieldPoint
public import StacksFrontier.AlgebraicGeometry.Divisors.InvertibleSheafGeneral
import StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniGeneratingSystem

/-! # Sections through a closed subset avoiding a finite set of closed points -/

public section

universe u

open CategoryTheory TopologicalSpace
open Stacks.Ample Stacks.SectionsVanishingOnSubscheme

namespace AlgebraicGeometry

attribute [local instance] InvertibleSheafGeneral.isInvertible_of_isInvertibleModule

variable {X : Scheme.{u}}

/-- Vanishing at an arbitrary point can be tested on its residue field. -/
theorem mem_zeroScheme_iff_pullback_residueField (M : X.Modules)
    [SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property M]
    (w : Γ(M, ⊤)) (x : X) :
    x ∈ (zeroScheme X M w).support ↔
      pullbackGlobalSections (X.fromSpecResidueField x) M w = 0 := by
  rw [pullbackSection_eq_zero_iff_factorsThrough_zeroScheme,
    Scheme.IdealSheafData.exists_lift_subschemeι_iff_range_subset_support,
    Scheme.range_fromSpecResidueField, Set.singleton_subset_iff, SetLike.mem_coe]

variable {k : Type u} [Field k] (p : X ⟶ Spec (.of k))
    (L : X.Modules) [IsInvertibleModule X L]

/-- Generation away from the base locus separates any outside point. -/
theorem exists_section_of_generatesOffSupport (I : X.IdealSheafData) (n : ℤ)
    (h : GeneratesOffSupport k p I L n) (x : X) (hx : x ∉ I.support) :
    ∃ w : Γ(tensorPowModule X L n, ⊤),
      (I.support : Set X) ⊆ ((zeroScheme X (tensorPowModule X L n) w).support : Set X) ∧
      x ∉ (zeroScheme X (tensorPowModule X L n) w).support := by
  let M := tensorPowModule X L n
  obtain ⟨t, ht⟩ := Stacks.StalkwiseGeneration.exists_mem_nvOpen_of_span_eq_top M
    (fun v : vanishingSections k p I L n ↦ v.val) x (h x hx)
  refine ⟨t.val, ?_, ?_⟩
  · have h0 : pullbackGlobalSections I.subschemeι M t.val = 0 := t.property
    exact Scheme.IdealSheafData.support_antitone
      (OrderDual.toDual_le_toDual.mp ((zeroScheme_isGreatest_vanishingClosedSubscheme
        X M t.val).2 h0))
  · intro hm
    exact notMem_supportSet_zeroScheme_of_mem_nonvanishingOpen M t.val ht
      (Scheme.IdealSheafData.mem_supportSet_iff_mem_support.mpr hm)

/-- Every sufficiently high power of an ample sheaf has a section vanishing
on `A` and nowhere vanishing on `T`. The construction uses a sum of sections,
one for each point of `T`, and works over finite fields. -/
theorem exists_bound_section_avoiding [IsProper p] (hL : IsAmple X L)
    {A T : Set X} (hA : IsClosed A) (hT : T.Finite) (hc : ∀ x ∈ T, IsClosed ({x} : Set X))
    (hd : Disjoint A T) :
    ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∃ w : Γ(tensorPowModule X L n, ⊤),
      A ⊆ ((zeroScheme X (tensorPowModule X L n) w).support : Set X) ∧
      ∀ x ∈ T, x ∉ (zeroScheme X (tensorPowModule X L n) w).support := by
  classical
  let _ := hT.fintype
  have hcl (x : T) : IsClosed (A ∪ (T \ {x.val})) := by
    refine hA.union ?_
    rw [← (T \ {x.val}).biUnion_of_singleton]
    exact hT.sdiff.isClosed_biUnion fun y hy ↦ hc y hy.1
  let I (x : T) := Scheme.IdealSheafData.vanishingIdeal
    (⟨A ∪ (T \ {x.val}), hcl x⟩ : Closeds X)
  have hI (x : T) : ((I x).support : Set X) = A ∪ (T \ {x.val}) :=
    Scheme.IdealSheafData.coe_support_vanishingIdeal _
  have hnot (x : T) : x.val ∉ (I x).support := by
    rw [← SetLike.mem_coe, hI]
    rintro (ha | ht)
    · exact Set.disjoint_left.mp hd ha x.property
    · exact ht.2 rfl
  choose m hm using fun x : T ↦ exists_bound_generatesOffSupport k p (I x) L hL
  obtain ⟨N, hN⟩ := (Set.finite_range m).bddAbove
  refine ⟨N, ?_⟩
  intro n hn
  choose w hw he using fun x : T ↦ exists_section_of_generatesOffSupport p L
    (I x) n (hm x n ((hN (Set.mem_range_self x)).trans hn)) x.val (hnot x)
  let M := tensorPowModule X L n
  refine ⟨∑ x, w x, ?_, ?_⟩
  · intro a ha
    rw [SetLike.mem_coe, mem_zeroScheme_iff_pullback_residueField, map_sum]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    rw [← mem_zeroScheme_iff_pullback_residueField]
    apply hw x
    rw [hI]
    exact Or.inl ha
  · intro a ha
    rw [mem_zeroScheme_iff_pullback_residueField, map_sum]
    let b : T := ⟨a, ha⟩
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
    · exact (mem_zeroScheme_iff_pullback_residueField M (w b) a).not.mp (he b)
    · intro x _ hxb
      rw [← mem_zeroScheme_iff_pullback_residueField]
      apply hw x
      rw [hI]
      exact Or.inr ⟨ha, fun h ↦ hxb (Subtype.ext (Eq.symm h))⟩

end AlgebraicGeometry
