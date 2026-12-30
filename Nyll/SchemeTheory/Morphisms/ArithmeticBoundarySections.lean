/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.SectionChange
public import Nyll.SchemeTheory.Morphisms.GenericSmooth
import Nyll.SchemeTheory.Morphisms.GenericPreimage

/-! # Splitting the boundary of an arithmetic family of smooth proper curves -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {S X : Scheme.{u}}
    (f : X ⟶ S) (Z : Set X)

private def HasSections (n : ℕ) : Prop :=
  ∃ (B Y : Scheme.{u}) (b : B ⟶ S) (i : Y ⟶ X) (g : Y ⟶ B),
    IsIntegral B ∧ IsAffine B ∧ Etale b ∧ IsPullback i g f b ∧
    Nonempty (DisjointSections g (i ⁻¹' Z) n)

variable [IsIntegral S] [IsLocallyNoetherian S] [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyConnected f] (hZ : IsClosed Z) (a : S ⟶ X) (ha : a ≫ f = 𝟙 _)
    (he : ∀ s, a s ∉ Z)

include ha he hZ in
omit [IsLocallyNoetherian S] in
private theorem exists_max_sections :
    ∃ n, HasSections f Z n ∧ ¬HasSections f Z (n + 1) := by
  classical
  let η := genericPoint S
  let K := S.residueField η
  let L := AlgebraicClosure K
  let z := Spec.algebraMap K L ≫ S.fromSpecResidueField η
  let N := ((pullback.fst f z) ⁻¹' Z).ncard
  have bound {n} (h : HasSections f Z n) : n ≤ N := by
    obtain ⟨B, Y, b, i, g, _, _, _, sq, ⟨s⟩⟩ := h
    apply card_disjointSections_le z f Z (finite_geometric_boundary z f Z hZ a ha he) _ sq s
    have hη : η ∈ Set.range b := (genericPoint_specializes (b (Classical.arbitrary B))).mem_open
      b.isOpenMap.isOpen_range (Set.mem_range_self _)
    obtain ⟨x, hx⟩ := hη
    exact ⟨x, hx.trans (S.fromSpecResidueField_apply η _).symm⟩
  have h0 : HasSections f Z 0 := by
    obtain ⟨V, hv, hx, -⟩ := exists_isAffineOpen_mem_and_subset
      (show η ∈ (⊤ : S.Opens) from trivial)
    have : Nonempty V.toScheme := ⟨⟨_, hx⟩⟩
    have := isIntegral_of_isOpenImmersion V.ι
    let b := V.ι
    exact ⟨_, _, V.ι, pullback.fst f b, pullback.snd f b, inferInstance, hv,
      inferInstance, IsPullback.of_hasPullback _ _,
      ⟨⟨Fin.elim0, isEmptyElim, isEmptyElim, fun _ => fun i => isEmptyElim i⟩⟩⟩
  refine ⟨_, Nat.findGreatest_spec (Nat.zero_le N) h0, fun h => ?_⟩
  exact Nat.not_succ_le_self _ (Nat.le_findGreatest (bound h) h)

include ha he hZ in
/-- After an étale change, a closed boundary
avoided by a section becomes a union of disjoint sections. -/
theorem exists_arithmetic_boundary_sections
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [IsDominant r]
    (hS : IsRegular S) :
    ∃ (B Y : Scheme.{u}) (b : B ⟶ S) (i : Y ⟶ X) (g : Y ⟶ B)
      (_ : IsIntegral B) (_ : IsAffine B) (_ : Etale b)
      (_ : IsPullback i g f b) (n : ℕ)
      (s : DisjointSections g (i ⁻¹' Z) n), ∀ y, i y ∈ Z → ∃ l, y ∈ Set.range (s.point l) := by
  obtain ⟨n, ⟨B, Y, b, i, g, _, _, _, sq, ⟨s⟩⟩, hmax⟩ :=
    exists_max_sections f Z hZ a ha he
  have : IsProper g := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  have : SmoothOfRelativeDimension 1 g :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) sq inferInstance
  have : Smooth g := SmoothOfRelativeDimension.smooth 1 g
  let U : Y.Opens := ⟨(⋃ l, Set.range (s.point l))ᶜ,
    (isClosed_iUnion_of_finite s.closed).isOpen_compl⟩
  have hz := hZ.preimage i.continuous
  have hη : genericPoint B ∉ g '' ((i ⁻¹' Z) ∩ (U : Set Y)) := by
    intro h
    have : IsDominant b := ⟨b.isOpenMap.isOpen_range.dense (Set.range_nonempty b)⟩
    have hB := isRegular_of_smooth b inferInstance hS
    obtain ⟨C, u, t, _, _, _, ht, ht'⟩ :=
      exists_arithmetic_multisection (b ≫ r) hB g _ hz U h
    have hs := (IsPullback.of_hasPullback g u).paste_horiz sq
    exact hmax ⟨_, _, u ≫ b, _, _, inferInstance, inferInstance, inferInstance, hs,
      s.extend u t ht ht'⟩
  have := LocallyOfFiniteType.isLocallyNoetherian b
  have := LocallyOfFiniteType.isLocallyNoetherian g
  have := QuasiCompact.compactSpace_of_compactSpace g
  have : IsNoetherian Y := ⟨⟩
  have hc : Topology.IsConstructible (i ⁻¹' Z) := by
    simpa only [compl_compl] using
      ((NoetherianSpace.isCompact _).isConstructible hz.isOpen_compl).compl
  obtain ⟨V, hV, hv⟩ := g.exists_generic_open_disjoint_image
    (hc.inter ((NoetherianSpace.isCompact _).isConstructible U.isOpen)) (genericPoint_spec B) hη
  obtain ⟨W, hw, hwη, hwv⟩ := exists_isAffineOpen_mem_and_subset hV
  have : Nonempty W.toScheme := ⟨⟨_, hwη⟩⟩
  have hs := (IsPullback.of_hasPullback g W.ι).paste_horiz sq
  refine ⟨_, _, W.ι ≫ b, _, _, isIntegral_of_isOpenImmersion W.ι, hw,
    inferInstance, hs, n, s.change W.ι, s.complete W.ι (hv.mono_left ?_)⟩
  rintro _ ⟨w, rfl⟩
  exact hwv w.property

end AlgebraicGeometry
