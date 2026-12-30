/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.MovingPoints
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.Pushforward

/-! # Detecting finitely many classes on a single inert curve -/

public section

universe u v w

open CategoryTheory TopologicalSpace AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory.Wiesend

variable {k : Type u} [Field k] [Finite k] {X Y : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [LocallyOfFiniteType p] [IsSeparated p]
    (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [IsSeparated q] [QuasiCompact q]

theorem push_fieldClass (i : X ⟶ Y) [IsFinite i] (hi : i ≫ q = p)
    {E : Type u} [Field E] [Finite E] (x : Spec (.of E) ⟶ X) :
    push p q i hi (fieldClass p x) = fieldClass q (x ≫ i) := by
  have := LocallyOfFiniteType.jacobsonSpace p
  have := LocallyOfFiniteType.jacobsonSpace q
  have := ZeroCycle.isFinite_fieldPoint p x
  simp only [fieldClass, push_cycles, ZeroCycle.fieldPoint_comp]

variable [QuasiCompact p] {T : Type v} [AddCommGroup T] (φ : Classes p →+ T)

local notation "R" C:max => AddMonoidHom.range (φ.comp
  (push (ClosedCurve.base C) p (ClosedCurve.inclusion C) (ClosedCurve.inclusion_base C)))

private def detected (U : Set X) (a : T) : Prop :=
  ∃ (S : Set X) (m : ℕ), S.Finite ∧ S ⊆ U ∧ 0 < m ∧
    ∀ (C : ClosedCurve p) {n : ℕ}, n.Coprime m →
      C.inclusion.LiftsFiniteFieldPoints S n → a ∈ R C

private def detectedSubgroup (U : Set X) : AddSubgroup T where
  carrier := {a | detected p φ U a}
  zero_mem' := ⟨∅, 1, Set.finite_empty, Set.empty_subset _, Nat.one_pos, fun _ _ _ _ ↦
    AddSubgroup.zero_mem _⟩
  add_mem' := by
    rintro a b ⟨S, m, hs, hu, hm, ha⟩ ⟨S', m', hs', hu', hm', hb⟩
    refine ⟨S ∪ S', m * m', hs.union hs', Set.union_subset hu hu', Nat.mul_pos hm hm', ?_⟩
    intro C n hc h
    obtain ⟨h₁, h₂⟩ := Nat.coprime_mul_iff_right.mp hc
    exact (R C).add_mem (ha C h₁ fun x hx ↦ h x (hx.trans Set.subset_union_left))
      (hb C h₂ fun x hx ↦ h x (hx.trans Set.subset_union_right))
  neg_mem' := by
    rintro a ⟨S, m, hs, hu, hm, ha⟩
    exact ⟨S, m, hs, hu, hm, fun C _ hc h ↦ (R C).neg_mem (ha C hc h)⟩

variable [IsIntegral X] [Smooth p] [TopologicalSpace T] [DiscreteTopology T]
    (ht : IsAddTorsion T) (hφ : Continuous φ)
    (hd : 0 < topologicalKrullDim X)

include ht hφ hd in
private theorem finite_support (U : X.Opens) (hu : (U : Set X).Nonempty)
    {B : Set T} (hB : B.Finite) (hb : B ⊆ φ.range) :
    ∃ (S : Set X) (m : ℕ), S.Finite ∧ S ⊆ U ∧ 0 < m ∧
      ∀ (C : ClosedCurve p) {n : ℕ}, n.Coprime m →
        C.inclusion.LiftsFiniteFieldPoints S n → B ⊆ R C := by
  have he : φ.range ≤ detectedSubgroup p φ U := by
    apply range_le_of_open_points p ht φ hφ hd U hu
    intro E _ _ x hx
    obtain ⟨m, hm, ha⟩ := (ht (φ (fieldClass p x))).exists_nsmul_eq_zero
    refine ⟨Set.range x, m, Set.finite_range x, hx, hm, ?_⟩
    intro C n hc hl
    obtain ⟨F, _, _, _, y, hy, hn⟩ := hl x Set.Subset.rfl
    refine mem_of_coprime_nsmul (R C) ha hc ⟨fieldClass C.base y, ?_⟩
    rw [AddMonoidHom.comp_apply, push_fieldClass, hy, fieldClass_extension, hn, map_nsmul]
  induction B, hB using Set.Finite.induction_on with
  | empty =>
    exact ⟨∅, 1, Set.finite_empty, Set.empty_subset _, Nat.one_pos, fun _ _ _ _ ↦
      Set.empty_subset _⟩
  | @insert b B _ _ ih =>
    obtain ⟨S, m, hs, hsU, hm, ha⟩ := he (hb (Set.mem_insert b B))
    obtain ⟨S', m', hs', hsU', hm', ha'⟩ := ih (Set.Subset.trans (Set.subset_insert _ _) hb)
    refine ⟨S ∪ S', m * m', hs.union hs', Set.union_subset hsU hsU', Nat.mul_pos hm hm', ?_⟩
    intro C n hc hl
    obtain ⟨h₁, h₂⟩ := Nat.coprime_mul_iff_right.mp hc
    exact Set.insert_subset (ha C h₁ fun x hx ↦ hl x (hx.trans Set.subset_union_left))
      (ha' C h₂ fun x hx ↦ hl x (hx.trans Set.subset_union_right))

include ht hφ hd in
/-- In an arbitrary discrete torsion quotient, a single curve can
simultaneously see any finite subset of the image and any finite
quotient of the étale fundamental group. -/
theorem exists_inert_detecting {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {z : Spec (.of Ω) ⟶ X} {G : Type w} [Group G] [Finite G]
    [TopologicalSpace G] [DiscreteTopology G] (δ : π₁ᵉᵗ(z) →ₜ* G)
    (hs : Function.Surjective δ) {B : Set T} (hB : B.Finite) (hb : B ⊆ φ.range) :
    ∃ C : ClosedCurve p, B ⊆ R C ∧
      ∀ {L : Type u} [Field L] [IsSepClosed L] (w : Spec (.of L) ⟶ C.normalized)
        (s : fiber (w ≫ C.inclusion) ≅ fiber z),
        Function.Surjective (pullbackQuotient δ C.inclusion w s) := by
  obtain ⟨Y, j, _, _, hm⟩ := exists_marked_normalized_open p hd
  obtain ⟨A, hA, hr⟩ := representatives_in_open p δ hs j
  let U : X.Opens := ⟨Set.range j, j.isOpenMap.isOpen_range⟩
  obtain ⟨S, m, hS, hu, hm', h⟩ :=
    finite_support p φ ht hφ hd U (Set.range_nonempty j) hB hb
  have hf := hS.preimage j.isOpenEmbedding.injective.injOn
  obtain ⟨n, C, _, hc, hl⟩ :=
    hm (hA.union hf) (Nat.card G * m) (Nat.mul_pos Nat.card_pos hm')
  obtain ⟨hc₁, hc₂⟩ := Nat.coprime_mul_iff_right.mp hc
  have hu' : S ⊆ j '' (j ⁻¹' S) := (Set.image_preimage_eq_of_subset hu).ge
  exact ⟨C, h C hc₂ (fun x hx ↦ hl x (hx.trans (hu'.trans
    (Set.image_mono Set.subset_union_right)))), fun w s ↦ hr.surjective hc₁
      (fun x hx ↦ hl x (hx.trans (Set.image_mono Set.subset_union_left))) w s⟩

end HigherDimensionalClassFieldTheory.Wiesend
