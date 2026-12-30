/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.JacobsonSpace

/-! # Specialization marks and nonclosed points in the boundary of a surface -/

public section

open Topology TopologicalSpace

variable {X : Type*} [TopologicalSpace X] [NoetherianSpace X] [QuasiSober X]

/-- A closed subset of a Noetherian quasi-sober space consisting of
closed points is finite. -/
theorem finite_of_isClosed_of_subset_closedPoints {T : Set X}
    (hc : IsClosed T) (h : T ⊆ closedPoints X) : T.Finite := by
  obtain ⟨S, hS, hs, hi, hT⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  rw [hT] at h ⊢
  refine hS.sUnion fun Z hZ ↦ ?_
  obtain ⟨η, hη⟩ := QuasiSober.sober (hi Z hZ) (hs Z hZ)
  have he : IsClosed ({η} : Set X) := h (Set.mem_sUnion.mpr ⟨Z, hZ, hη.mem⟩)
  rw [← hη.def, he.closure_eq]
  exact Set.finite_singleton η

variable [T0Space X] [IrreducibleSpace X]

omit [NoetherianSpace X] in
private theorem closed_of_specializes_in_proper_component
    (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞))
    {η x : X} (hη : η ≠ genericPoint X) (hxη : η ⤳ x) (hx : x ≠ η) :
    IsClosed ({x} : Set X) := by
  let C (z : X) : IrreducibleCloseds X :=
    ⟨closure {z}, isIrreducible_singleton.closure, isClosed_closure⟩
  have hlt {z t : X} (h : z ⤳ t) (hne : t ≠ z) : C t < C z := by
    refine lt_of_le_of_ne (specializes_iff_closure_subset.mp h) fun he ↦ hne ?_
    exact (inseparable_iff_closure_eq.mpr (congrArg IrreducibleCloseds.carrier he)).eq
  have hcl : closure ({x} : Set X) = {x} := by
    refine Set.Subset.antisymm (fun y hy ↦ ?_) subset_closure
    change y = x
    by_contra hne
    have h₀ := hlt (specializes_iff_mem_closure.mpr hy) hne
    have h₁ := hlt hxη hx
    have h₂ := hlt (genericPoint_specializes η) hη
    have hchain : ∃ l : LTSeries (IrreducibleCloseds X), l.length = 3 :=
      ⟨(((RelSeries.singleton _ (C y)).snoc (C x)
        (by simpa only [Set.mem_ofPred_eq, RelSeries.last_singleton] using h₀)).snoc (C η)
        (by simpa only [Set.mem_ofPred_eq, RelSeries.last_snoc] using h₁)).snoc (C (genericPoint X))
        (by simpa only [Set.mem_ofPred_eq, RelSeries.last_snoc] using h₂), rfl⟩
    have h32 : ((3 : ℕ) : WithBot ℕ∞) ≤ ((2 : ℕ) : WithBot ℕ∞) :=
      (Order.le_krullDim_iff.mpr hchain).trans hd
    exact absurd h32 (by decide)
  rw [← hcl]
  exact isClosed_closure

/-- In dimension at most two the nonclosed points of any proper
closed subset form a finite set. These are the generic points of the
curve components of the boundary. -/
theorem finite_nonclosedPoints_of_isClosed_of_ne_univ
    (hd : topologicalKrullDim X ≤ ((2 : ℕ) : WithBot ℕ∞))
    {T : Set X} (hc : IsClosed T) (hne : T ≠ Set.univ) :
    {x ∈ T | ¬ IsClosed ({x} : Set X)}.Finite := by
  obtain ⟨S, hS, hs, hi, hT⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  have hZ (Z : Set X) (hZ : Z ∈ S) :
      {x ∈ Z | ¬ IsClosed ({x} : Set X)}.Finite := by
    obtain ⟨η, hη⟩ := QuasiSober.sober (hi Z hZ) (hs Z hZ)
    have hη' : η ≠ genericPoint X := by
      rintro rfl
      apply hne
      rw [hT]
      have hZu : Z = Set.univ := hη.def.symm.trans (genericPoint_spec X).def
      exact Set.eq_univ_of_forall fun x ↦ Set.mem_sUnion.mpr
        ⟨Z, hZ, hZu.symm ▸ Set.mem_univ x⟩
    refine (Set.finite_singleton η).subset ?_
    rintro x ⟨hx, hxc⟩
    change x = η
    exact of_not_not fun h ↦ hxc
      (closed_of_specializes_in_proper_component hd hη' (hη.specializes hx) h)
  refine (hS.biUnion hZ).subset ?_
  rintro x ⟨hx, hxc⟩
  rw [hT] at hx
  obtain ⟨Z, hZ, hxZ⟩ := Set.mem_sUnion.mp hx
  exact Set.mem_iUnion.mpr ⟨Z, Set.mem_iUnion.mpr ⟨hZ, hxZ, hxc⟩⟩

/-- Mark a closed specialization of each of finitely many points, and a
closed point off all their closures. All marks can avoid a prescribed
finite set of closed points. -/
theorem exists_finite_specialization_marks
    {X : Type*} [TopologicalSpace X] [T0Space X] [IrreducibleSpace X] [QuasiSober X]
    [JacobsonSpace X]
    (hd : ¬ topologicalKrullDim X ≤ 0) {A S : Set X} (hA : A.Finite)
    (ha : ∀ η ∈ A, ¬ IsClosed ({η} : Set X) ∧ η ≠ genericPoint X)
    (hS : S.Finite) (hs : ∀ x ∈ S, IsClosed ({x} : Set X)) :
    ∃ T : Set X, T.Finite ∧ (∀ x ∈ T, IsClosed ({x} : Set X)) ∧ Disjoint S T ∧
      T.Nonempty ∧ ∀ η ∈ A, (∃ x ∈ T, η ⤳ x) ∧ (∃ y ∈ T, ¬ η ⤳ y) := by
  have hSc : IsClosed S := by
    rw [← S.biUnion_of_singleton]
    exact hS.isClosed_biUnion hs
  have hη : genericPoint X ∉ S := by
    intro h
    have he := (hs _ h).closure_eq.symm.trans (genericPoint_spec X).def
    have hpt (x : X) : x = genericPoint X := by
      change x ∈ ({genericPoint X} : Set X)
      rw [he]
      exact Set.mem_univ x
    have : Subsingleton X := ⟨fun x y ↦ (hpt x).trans (hpt y).symm⟩
    exact hd (topologicalKrullDim_zero_of_discreteTopology X)
  let C := ⋃ η ∈ A, closure ({η} : Set X)
  have hC : IsClosed C := hA.isClosed_biUnion fun _ _ ↦ isClosed_closure
  have hηC : genericPoint X ∉ C := by
    intro h
    obtain ⟨η, hη⟩ := Set.mem_iUnion.mp h
    obtain ⟨hAη, he⟩ := Set.mem_iUnion.mp hη
    exact (ha η hAη).2
      (((specializes_iff_mem_closure.mpr he).antisymm (genericPoint_specializes η)).eq)
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints
    (show ((S ∪ C)ᶜ).Nonempty from
      ⟨genericPoint X, fun h ↦ h.elim hη hηC⟩) (hSc.union hC).isOpen_compl.isLocallyClosed
  have chooseMark (η : A) : ∃ x : X, η.val ⤳ x ∧ x ∉ S ∧ IsClosed ({x} : Set X) := by
    have hne : (closure ({η.val} : Set X) ∩ Sᶜ).Nonempty :=
      ⟨η.val, subset_closure rfl, fun h ↦ (ha η η.property).1 (hs _ h)⟩
    obtain ⟨x, ⟨hx, hxS⟩, hxc⟩ := nonempty_inter_closedPoints hne
      (isClosed_closure.isLocallyClosed.inter hSc.isOpen_compl.isLocallyClosed)
    exact ⟨x, specializes_iff_mem_closure.mpr hx, hxS, hxc⟩
  choose x hx hxS hxc using chooseMark
  have : Finite A := hA
  refine ⟨insert y (Set.range x), (Set.finite_range x).insert _, ?_, ?_,
    Set.insert_nonempty _ _, ?_⟩
  · rintro z (rfl | ⟨η, rfl⟩)
    · exact hyc
    exact hxc η
  · rw [Set.disjoint_left]
    rintro z hz (rfl | ⟨η, rfl⟩)
    · exact hy (Or.inl hz)
    exact hxS η hz
  · intro η hηA
    let a : A := ⟨η, hηA⟩
    refine ⟨⟨x a, Set.mem_insert_of_mem _ (Set.mem_range_self a), hx a⟩,
      ⟨y, Set.mem_insert _ _, ?_⟩⟩
    intro h
    exact hy (Or.inr (Set.mem_iUnion.mpr ⟨η, Set.mem_iUnion.mpr ⟨hηA, h.mem_closure⟩⟩))
