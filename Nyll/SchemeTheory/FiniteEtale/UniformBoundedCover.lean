/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.FiniteEtale.UniformBoundedAbelianCover

/-! # Simultaneous detection of quotients of bounded order -/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace IsLocalRing

namespace AlgebraicGeometry.FiniteEtaleOver

variable {X S : Scheme.{u}}

/-- Every representation into a finite group of order at most `n` factors
through the permutation action on the fibre of `V`. The universe includes
the actual quotient of the fundamental group by an open normal subgroup. -/
def DetectsBoundedQuotients [ConnectedSpace X] (V : FiniteEtaleOver X)
    (x : GeometricPoint X) (n : ℕ) : Prop :=
  ∀ σ : EtaleFundamentalGroup X x,
    (∀ z : finiteEtaleFiber x V, (σ.asIso.app V).hom z = z) →
    ∀ (A : Type (u + 1)) [Group A] [Finite A] [TopologicalSpace A] [DiscreteTopology A],
      Nat.card A ≤ n → ∀ χ : EtaleFundamentalGroup X x →ₜ* A, χ σ = 1

namespace DetectsBoundedQuotients

section Transport

variable [ConnectedSpace X] {x : GeometricPoint X} {n : ℕ} {V W : FiniteEtaleOver X}

/-- Detection persists under embedding a cover into a larger one. -/
theorem of_mono (hV : DetectsBoundedQuotients V x n) (j : V ⟶ W) [Mono j.left] :
    DetectsBoundedQuotients W x n := by
  intro σ hσ
  apply hV σ
  intro z
  have hn := congrArg (fun g ↦ g z) (NatTrans.naturality σ.asIso.hom j)
  change (σ.asIso.app W).hom ((finiteEtaleFiberFunctor x).map j z) =
    (finiteEtaleFiberFunctor x).map j ((σ.asIso.app V).hom z) at hn
  rw [hσ] at hn
  apply Subtype.ext
  apply (cancel_mono j.left).mp
  exact congrArg Subtype.val hn.symm

/-- Transport detection along a morphism surjecting on fundamental groups. -/
theorem of_surjective [ConnectedSpace S] (p : X ⟶ S) {U : FiniteEtaleOver S}
    (h : DetectsBoundedQuotients ((finiteEtaleBaseChange p).obj U) x n)
    (hp : Function.Surjective (etaleFundamentalGroupMap p x)) :
    DetectsBoundedQuotients U (x.map p) n := by
  intro σ hσ A _ _ _ _ hA χ
  obtain ⟨τ, rfl⟩ := hp σ
  apply h τ _ A hA (χ.comp (etaleFundamentalGroupMap p x))
  intro z
  apply (finiteEtaleFiberProjectionEquiv p x U).injective
  exact (etaleFundamentalGroupMap_finiteEtaleFiberProjection p x U τ z).trans (hσ _)

end Transport

/-- **Specialization of detection.** Surjectivity of proper flat specialization
with geometrically reduced special fibre allows one common cover to handle
every residue characteristic, including orders divisible by it. -/
theorem of_specializes (f : X ⟶ S) [IsProper f] [Flat f] [GeometricallyConnected f]
    (s' s : GeometricPoint S)
    (hspec : s'.hom (closedPoint s'.residueField) ⤳ s.hom (closedPoint s.residueField))
    (hred : GeometricallyReduced
      (f.fiberToSpecResidueField (s.hom (closedPoint s.residueField))))
    (x' : GeometricPoint (fiberOverGeometricPoint f s'))
    (x : GeometricPoint (fiberOverGeometricPoint f s))
    {V : FiniteEtaleOver X} {n : ℕ}
    (h : DetectsBoundedQuotients ((finiteEtaleBaseChange (pullback.fst f s'.hom)).obj V) x' n) :
    DetectsBoundedQuotients ((finiteEtaleBaseChange (pullback.fst f s.hom)).obj V) x n := by
  obtain ⟨sp, hsp⟩ := exists_continuousMonoidHom_isSpecializationMap f s' s hspec x' x
  have hsur := surjective_isSpecializationMap_of_isProper_of_flat f s' s hred x' x sp hsp
  intro σ hσ A _ _ _ _ hA χ
  obtain ⟨γ, rfl⟩ := hsur σ
  exact h γ
    (DetectsAbelianQuotients.fixes_of_isSpecializationMap f s' s x' x sp hsp V γ hσ)
    A hA (χ.comp sp)

variable [IsIntegral S]

/-- Transport detection across an isomorphism of covers. -/
theorem of_iso {Y : Scheme.{u}} [ConnectedSpace Y]
    {x : GeometricPoint Y} {n : ℕ} {V W : FiniteEtaleOver Y}
    (hV : DetectsBoundedQuotients V x n) (e : V ≅ W) :
    DetectsBoundedQuotients W x n := by
  have := mono_left_of_iso e
  exact hV.of_mono e.hom

/-- Spread the generic detecting cover up to domination, preserving the
detection property on the geometric generic fibre of the restricted family. -/
theorem exists_spread_cover (f : X ⟶ S) [IsProper f] [Smooth f]
    [GeometricallyConnected f] (n : ℕ) (x : GeometricPoint (geometricGenericFibre f))
    (V : FiniteEtaleOver (geometricGenericFibre f)) (hV : V.DetectsBoundedQuotients x n) :
    ∃ (U : S.Opens) (hU : genericPoint S ∈ U), IsAffineOpen U ∧
      let b := algebraicClosureGeometricPoint S.functionField (AlgebraicClosure S.functionField)
      let t := b.map (U.fromSpecStalkOfMem (genericPoint S) hU)
      let q := pullback.fst U.ι f
      ∃ (W : FiniteEtaleOver (pullback U.ι f))
        (z : GeometricPoint (fiberOverGeometricPoint q t)),
        DetectsBoundedQuotients ((finiteEtaleBaseChange (pullback.fst q t.hom)).obj W) z n := by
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
  have hgen : DetectsBoundedQuotients ((finiteEtaleBaseChange r).obj W) (x.map d.hom) n := by
    refine of_surjective d.hom ?_ (surjective_etaleFundamentalGroupMap_of_isIso _ x)
    exact ((hZ.of_iso ((finiteEtaleBaseChange a).mapIso e)).of_iso
      ((finiteEtaleBaseChangeComp a g (a ≫ g) rfl).symm.app W)).of_iso
      ((finiteEtaleBaseChangeComp d.hom r (a ≫ g) hd.symm).app W)
  exact ⟨U, hU, hUa, W, x.map d.hom, hgen⟩

/-- If the geometric generic fibre admits one detecting cover, the family
over an affine open around the generic point admits a cover detecting all
bounded quotients of every geometric fibre simultaneously. -/
theorem exists_uniform_cover (f : X ⟶ S) [IsProper f] [Smooth f]
    [GeometricallyConnected f] (n : ℕ) (x : GeometricPoint (geometricGenericFibre f))
    (V : FiniteEtaleOver (geometricGenericFibre f)) (hV : V.DetectsBoundedQuotients x n) :
    ∃ U : S.Opens, genericPoint S ∈ U ∧ IsAffineOpen U ∧
      ∃ W : FiniteEtaleOver (pullback U.ι f),
        ∀ (s : GeometricPoint U.toScheme)
          (y : GeometricPoint (fiberOverGeometricPoint (pullback.fst U.ι f) s)),
          DetectsBoundedQuotients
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

end DetectsBoundedQuotients

end AlgebraicGeometry.FiniteEtaleOver
