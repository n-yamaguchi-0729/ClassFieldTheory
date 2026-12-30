/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.FiniteEtale.StalkCoverSpreading
public import Nyll.SchemeTheory.FiniteEtale.BoundedAbelianSpecialization
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.AlgebraicBaseChangeDomination
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleDomination
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.GaloisCategory.FieldFundamentalGroup.FiberComparison
public import StacksFrontier.RingTheory.Smooth.GeometricallyReducedFibres
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Spreading a detecting cover of the geometric generic fibre

First dominate the cover by one over the function field, then spread that
cover and specialize it. The assertion is simultaneous for all geometric
points of a single open subscheme of the base.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing

namespace AlgebraicGeometry

variable {S X : Scheme.{u}} [IsIntegral S]

/-- The fibre obtained by first restricting to the generic point and then
extending the function field to its algebraic closure. -/
noncomputable abbrev geometricGenericFibre (f : X ⟶ S) : Scheme.{u} :=
  fiberOverGeometricPoint (pullback.fst (S.fromSpecStalk (genericPoint S)) f)
    (algebraicClosureGeometricPoint S.functionField (AlgebraicClosure S.functionField))

/-- The geometric generic point still specializes to every geometric point
after passing to an open neighbourhood of its image. -/
theorem specializes_geometricGenericPoint_of_mem (U : S.Opens)
    (hU : genericPoint S ∈ U) (s : GeometricPoint U.toScheme) :
    let b := algebraicClosureGeometricPoint S.functionField (AlgebraicClosure S.functionField)
    let t := b.map (U.fromSpecStalkOfMem (genericPoint S) hU)
    t.hom (closedPoint t.residueField) ⤳ s.hom (closedPoint s.residueField) := by
  intro b t
  apply U.ι.isOpenEmbedding.isInducing.specializes_iff.mp
  let z : b.source := closedPoint b.residueField
  change U.ι ((b.hom ≫ U.fromSpecStalkOfMem (genericPoint S) hU) z) ⤳ _
  rw [← Scheme.Hom.comp_apply, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι,
    Scheme.Hom.comp_apply]
  have hpt : b.hom z = closedPoint S.functionField :=
    Subsingleton.elim _ _
  rw [hpt, Scheme.fromSpecStalk_closedPoint]
  exact genericPoint_specializes _

namespace FiniteEtaleOver.DetectsAbelianQuotients

/-- Transport detection across an isomorphism of covers. -/
theorem of_iso {Y : Scheme.{u}} [ConnectedSpace Y]
    {x : GeometricPoint Y} {n : ℕ} {V W : FiniteEtaleOver Y}
    (hV : DetectsAbelianQuotients V x n) (e : V ≅ W) :
    DetectsAbelianQuotients W x n := by
  have := mono_left_of_iso e
  exact hV.of_mono e.hom

/-- Spread the generic detecting cover up to domination, preserving the
detection property on the geometric generic fibre of the restricted family. -/
theorem exists_spread_cover (f : X ⟶ S) [IsProper f] [Smooth f]
    [GeometricallyConnected f] (n : ℕ) (x : GeometricPoint (geometricGenericFibre f))
    (V : FiniteEtaleOver (geometricGenericFibre f)) (hV : V.DetectsAbelianQuotients x n) :
    ∃ (U : S.Opens) (hU : genericPoint S ∈ U), IsAffineOpen U ∧
      let b := algebraicClosureGeometricPoint S.functionField (AlgebraicClosure S.functionField)
      let t := b.map (U.fromSpecStalkOfMem (genericPoint S) hU)
      let q := pullback.fst U.ι f
      ∃ (W : FiniteEtaleOver (pullback U.ι f))
        (z : GeometricPoint (fiberOverGeometricPoint q t)),
        DetectsAbelianQuotients ((finiteEtaleBaseChange (pullback.fst q t.hom)).obj W) z n := by
  let η := S.fromSpecStalk (genericPoint S)
  let p := pullback.fst η f
  let b := algebraicClosureGeometricPoint S.functionField (AlgebraicClosure S.functionField)
  let a := pullback.fst p b.hom
  have : CompactSpace ↥(pullback η f) := QuasiCompact.compactSpace_of_compactSpace p
  have : QuasiSeparatedSpace ↥(pullback η f) := quasiSeparatedSpace_of_quasiSeparated p
  obtain ⟨Z, j, hj⟩ := dominatesFiniteEtale_pullbackFst_of_isAlgebraic S.functionField
    (AlgebraicClosure S.functionField) p V
  have hZ := hV.of_mono j
  obtain ⟨U, hU, g, hUa, hg, W, ⟨e⟩⟩ :=
    exists_finiteEtale_model_of_fromSpecStalk f (genericPoint S) Z
  let q := pullback.fst U.ι f
  let t := b.map (U.fromSpecStalkOfMem (genericPoint S) hU)
  have hs : IsPullback (a ≫ g) (pullback.snd p b.hom) q t.hom :=
    (IsPullback.of_hasPullback p b.hom).paste_horiz hg
  let r := pullback.fst q t.hom
  let d : geometricGenericFibre f ≅ fiberOverGeometricPoint q t :=
    hs.isoIsPullback _ _ (IsPullback.of_hasPullback q t.hom)
  have hd : d.hom ≫ r = a ≫ g :=
    hs.isoIsPullback_hom_fst _ _ (IsPullback.of_hasPullback q t.hom)
  have hgen : DetectsAbelianQuotients ((finiteEtaleBaseChange r).obj W) (x.map d.hom) n := by
    refine of_surjective d.hom ?_ (surjective_etaleFundamentalGroupMap_of_isIso _ x)
    exact ((hZ.of_iso ((finiteEtaleBaseChange a).mapIso e)).of_iso
      ((finiteEtaleBaseChangeComp a g (a ≫ g) rfl).symm.app W)).of_iso
      ((finiteEtaleBaseChangeComp d.hom r (a ≫ g) hd.symm).app W)
  exact ⟨U, hU, hUa, W, x.map d.hom, hgen⟩

/-- If the geometric generic fibre admits one detecting cover, the family
over an affine open around the generic point admits a cover detecting all
bounded abelian quotients of every geometric fibre simultaneously. -/
theorem exists_uniform_cover (f : X ⟶ S) [IsProper f] [Smooth f]
    [GeometricallyConnected f] (n : ℕ) (x : GeometricPoint (geometricGenericFibre f))
    (V : FiniteEtaleOver (geometricGenericFibre f)) (hV : V.DetectsAbelianQuotients x n) :
    ∃ U : S.Opens, genericPoint S ∈ U ∧ IsAffineOpen U ∧
      ∃ W : FiniteEtaleOver (pullback U.ι f),
        ∀ (s : GeometricPoint U.toScheme)
          (y : GeometricPoint (fiberOverGeometricPoint (pullback.fst U.ι f) s)),
          DetectsAbelianQuotients
            ((finiteEtaleBaseChange (pullback.fst (pullback.fst U.ι f) s.hom)).obj W) y n := by
  obtain ⟨U, hU, hUa, W, z, hgen⟩ := exists_spread_cover f n x V hV
  let q := pullback.fst U.ι f
  let b := algebraicClosureGeometricPoint S.functionField (AlgebraicClosure S.functionField)
  let t := b.map (U.fromSpecStalkOfMem (genericPoint S) hU)
  refine ⟨U, hU, hUa, W, ?_⟩
  intro s y
  have hred : GeometricallyReduced
      (q.fiberToSpecResidueField (s.hom (closedPoint s.residueField))) := by
    change GeometricallyReduced (pullback.snd q
      (U.toScheme.fromSpecResidueField (s.hom (closedPoint s.residueField))))
    exact geometricallyReduced_of_smooth _
  exact of_specializes q t s (specializes_geometricGenericPoint_of_mem U hU s)
    hred z y hgen

end FiniteEtaleOver.DetectsAbelianQuotients

end AlgebraicGeometry
