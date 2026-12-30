/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Morphisms.SectionChange
public import Nyll.SchemeTheory.Morphisms.FrobeniusMultisection
import Nyll.SchemeTheory.Morphisms.GenericPreimage
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth

/-! # Splitting the boundary of a family of smooth proper curves -/

public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry

variable {k : Type u} [Field k] [Fintype k] {S X : Scheme.{u}}
    (r : S ⟶ Spec (.of k)) (f : X ⟶ S) (Z : Set X)

private def HasSections (n : ℕ) : Prop :=
  ∃ (B Y : Scheme.{u}) (b : B ⟶ S) (d : ℕ) (i : Y ⟶ X) (g : Y ⟶ B),
    IsIntegral B ∧ IsAffine B ∧ Etale b ∧ IsPullback i g f (b ≫ r.frobeniusPower d) ∧
    Nonempty (DisjointSections g (i ⁻¹' Z) n)

variable [IsIntegral S] [Smooth r] [IsProper f] [SmoothOfRelativeDimension 1 f]
    [GeometricallyConnected f] (hZ : IsClosed Z) (a : S ⟶ X) (ha : a ≫ f = 𝟙 _)
    (he : ∀ s, a s ∉ Z)

include ha he hZ in
private theorem exists_max_sections :
    ∃ n, HasSections r f Z n ∧ ¬HasSections r f Z (n + 1) := by
  classical
  let η := genericPoint S
  let K := S.residueField η
  let L := AlgebraicClosure K
  let z := Spec.algebraMap K L ≫ S.fromSpecResidueField η
  let N := ((pullback.fst f z) ⁻¹' Z).ncard
  have bound {n} (h : HasSections r f Z n) : n ≤ N := by
    obtain ⟨B, Y, b, d, i, g, _, _, _, sq, ⟨s⟩⟩ := h
    have : LocallyOfFiniteType (r.frobeniusPower d ≫ r) := by
      rw [r.frobeniusPower_over]
      infer_instance
    have := locallyOfFiniteType_of_comp (r.frobeniusPower d) r
    apply card_disjointSections_le z f Z (finite_geometric_boundary z f Z hZ a ha he) _ sq s
    have hη : η ∈ Set.range b := (genericPoint_specializes (b (Classical.arbitrary B))).mem_open
      b.isOpenMap.isOpen_range (Set.mem_range_self _)
    obtain ⟨x, hx⟩ := hη
    exact ⟨x, (r.frobeniusPower_apply d (b x)).trans
      (hx.trans (S.fromSpecResidueField_apply η _).symm)⟩
  have h0 : HasSections r f Z 0 := by
    obtain ⟨V, _, hv, _⟩ := Smooth.exists_isAffineOpen_isIntegral_nhd r η
    let b := V.ι ≫ r.frobeniusPower 0
    exact ⟨_, _, V.ι, 0, pullback.fst f b, pullback.snd f b, inferInstance, hv,
      inferInstance, IsPullback.of_hasPullback _ _,
      ⟨⟨Fin.elim0, isEmptyElim, isEmptyElim, fun _ => fun i => isEmptyElim i⟩⟩⟩
  refine ⟨_, Nat.findGreatest_spec (Nat.zero_le N) h0, fun h => ?_⟩
  exact Nat.not_succ_le_self _ (Nat.le_findGreatest (bound h) h)

include ha he hZ in
/-- After a Frobenius power and an étale change, a closed boundary
avoided by a section becomes a union of disjoint sections. -/
theorem exists_disjoint_boundary_sections :
    ∃ (B Y : Scheme.{u}) (b : B ⟶ S) (d : ℕ) (i : Y ⟶ X) (g : Y ⟶ B)
      (_ : IsIntegral B) (_ : IsAffine B) (_ : Etale b)
      (_ : IsPullback i g f (b ≫ r.frobeniusPower d)) (n : ℕ)
      (s : DisjointSections g (i ⁻¹' Z) n), ∀ y, i y ∈ Z → ∃ l, y ∈ Set.range (s.point l) := by
  obtain ⟨n, ⟨B, Y, b, d, i, g, _, _, _, sq, ⟨s⟩⟩, hmax⟩ :=
    exists_max_sections r f Z hZ a ha he
  have : IsProper g := MorphismProperty.of_isPullback (P := @IsProper) sq inferInstance
  have : SmoothOfRelativeDimension 1 g :=
    MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) sq inferInstance
  have : Smooth g := SmoothOfRelativeDimension.smooth 1 g
  let U : Y.Opens := ⟨(⋃ l, Set.range (s.point l))ᶜ,
    (isClosed_iUnion_of_finite s.closed).isOpen_compl⟩
  have hz := hZ.preimage i.continuous
  have hη : genericPoint B ∉ g '' ((i ⁻¹' Z) ∩ (U : Set Y)) := by
    intro h
    obtain ⟨m, C, φ, t, _, _, _, ht, ht'⟩ :=
      exists_frobenius_multisection_closed (b ≫ r) g _ hz U h
    let u := φ ≫ (b ≫ r).frobeniusPower m
    have hs := (IsPullback.of_hasPullback g u).paste_horiz sq
    have hu : u ≫ b ≫ r.frobeniusPower d = (φ ≫ b) ≫ r.frobeniusPower (m + d) := by
      unfold u
      rw [Category.assoc, ← Category.assoc _ b, Scheme.Hom.frobeniusPower_naturality _ r,
        Category.assoc, Category.assoc, r.frobeniusPower_add]
    rw [hu] at hs
    exact hmax ⟨_, _, φ ≫ b, m + d, _, _, inferInstance, inferInstance, inferInstance, hs,
      s.extend u t ht ht'⟩
  have := LocallyOfFiniteType.isLocallyNoetherian (b ≫ r)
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
  rw [← Category.assoc W.ι] at hs
  refine ⟨_, _, W.ι ≫ b, d, _, _, isIntegral_of_isOpenImmersion W.ι, hw,
    inferInstance, hs, n, s.change W.ι, s.complete W.ι (hv.mono_left ?_)⟩
  rintro _ ⟨w, rfl⟩
  exact hwv w.property

end AlgebraicGeometry
