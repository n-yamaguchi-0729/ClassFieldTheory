/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataFamilyTrivialization
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataFamilyBound
public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.DataEtaleDescent
public import Nyll.SchemeTheory.Morphisms.ArithmeticSplitBoundary
import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SplittingDensity
import Nyll.EtaleFundamentalGroups.Frobenius.LiftCriterion

/-! # Primary bounds in families with realizable sections -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open CategoryTheory.PreGaloisCategory ProCGroups.ProC.OpenNormalSubgroup

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

variable {X S A : Scheme.{u}} [IsIntegral S] [IsIntegral A]
    (r : S ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType r] [IsSeparated r] [QuasiCompact r]
    (f : X ⟶ S) [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f]
    (j : A ⟶ X) [IsOpenImmersion j] [QuasiCompact j]
    (s : S ⟶ A) (hs : s ≫ j ≫ f = 𝟙 S)
    {D : SplittingRule A} {ℓ : ℕ} (h : AbelianDatum (j ≫ f ≫ r) D)
    (hS : IsRegular S) (hℓ : ℓ.Prime) (hp : D.IsPrimary ℓ) (ht : (D.pull s).Realizable)
    (hb : (HasSplitBoundary f j ∧ IsUnit (ℓ : Γ(S, ⊤))) ∨
      ∀ {E : Type u} [Field E] [Finite E] (w : Spec (.of E) ⟶ S), FibreLabel f j D w 1)

include hs h hS hℓ hp ht hb in
/-- After trivializing the section we obtain a bound on the open set of
Frobenius elements which split in its realizing cover. -/
theorem AbelianDatum.bound_of_section : ∃ m : ℕ, D.Exponent (ℓ ^ m) := by
  have := isNormal_of_isRegular S hS
  let z := A.algClosedPointHom (Classical.arbitrary A)
  let y := z ≫ j ≫ f
  obtain ⟨N, hn⟩ := ht _ y
  obtain ⟨W, hW, w, hw⟩ := exists_galois_object_point_stabilizer_eq_any_universe (fiber y) N
  have := connectedSpace_left_of_isConnected W
  have := (normal_cover W).1
  let b : W.left ⟶ S := W.hom
  have : IsFiniteEtale b := W.prop
  let d := pullback.snd f b
  let i := pullback.fst f b
  let m := pullback.snd j i
  let a := pullback.fst j i
  have sq : IsPullback i d f b := IsPullback.of_hasPullback _ _
  have sj : IsPullback a m j i := IsPullback.of_hasPullback _ _
  obtain ⟨_, _, t, ht₁, ht₂⟩ := exists_integral_pointed_lift f j sq
    (b ≫ s) (by rw [Category.assoc, hs, Category.comp_id])
  have ht' : ((D.pull a).pull t).Trivial := by
    rw [SplittingRule.pull_comp, show t ≫ a = b ≫ s from ht₂, ← SplittingRule.pull_comp]
    intro E _ _ x
    obtain ⟨g, hg⟩ := exists_fieldFrobenius y (x ≫ b)
    apply (hn _ hg).mp
    change g ∈ N.toSubgroup
    rw [← hw]
    exact (hg.mem_stabilizer_iff_lift W w).mpr ⟨x, rfl⟩
  obtain ⟨k, hk⟩ := (h.pull (m ≫ d ≫ b ≫ r) a).bound_of_family (b ≫ r) d m t ht₁
    (isRegular_of_smooth b inferInstance hS) hℓ (SplittingRule.IsPrimary.pull hp a) ht'
    (by
      rcases hb with ⟨hspl, hunit⟩ | hU
      · exact Or.inl ⟨hspl.change sq sj, by simpa only [map_natCast] using hunit.map b.appTop.hom⟩
      · exact Or.inr (fun v => FibreLabel.change r f j sq sj v (hU _)))
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  let ρ := (quotientProj N).comp (fundamentalGroupHom (j ≫ f) z)
  refine h.bound_of_open (z := z) (isRegular_of_smooth (j ≫ f) inferInstance hS) hℓ hp
    (ρ ⁻¹' {1}) ((isOpen_discrete _).preimage ρ.continuous) ⟨1, map_one ρ⟩
    (pow_pos hℓ.pos k) ?_
  intro E _ _ x g hg he
  have hg' := hg.map (j ≫ f)
  have hmem : fundamentalGroupHom (j ≫ f) z g ∈ N.toSubgroup := quotientProj_eq_one_iff.mp he
  rw [← hw] at hmem
  obtain ⟨v, hv⟩ := (hg'.mem_stabilizer_iff_lift W w).mp hmem
  let u := sq.lift (x ≫ j) v ((Category.assoc ..).trans hv.symm)
  let l := sj.lift x u (sq.lift_fst _ _ _).symm
  have hl : l ≫ a = x := sj.lift_fst _ _ _
  rw [← hl, ← SplittingRule.after_pull]
  exact hk l

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
