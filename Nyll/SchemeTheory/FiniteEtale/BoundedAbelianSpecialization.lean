/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.FiniteEtale.BoundedAbelianDetection
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.SpecializationMapConstruction
public import StacksFrontier.AlgebraicGeometry.FundamentalGroup.SpecializationSurjective

/-! # Detecting bounded abelian quotients under specialization

A finite étale cover detects the finite abelian quotients of exponent dividing
`n` if the kernel of its permutation action is contained in all their kernels.
This condition passes from the geometric generic fibre to every geometric
fibre of a smooth proper family with geometrically connected fibres.
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits IsLocalRing

namespace AlgebraicGeometry.FiniteEtaleOver

variable {X S : Scheme.{u}}

namespace DetectsAbelianQuotients

/-- If the specialized element fixes the whole fibre of a cover, the
original element does as well. This uses the comparison over a strict
henselization in the definition of a specialization map. -/
theorem fixes_of_isSpecializationMap (f : X ⟶ S) [IsProper f] [GeometricallyConnected f]
    (s' s : GeometricPoint S) (x' : GeometricPoint (fiberOverGeometricPoint f s'))
    (x : GeometricPoint (fiberOverGeometricPoint f s))
    (sp : EtaleFundamentalGroup (fiberOverGeometricPoint f s') x' →ₜ*
      EtaleFundamentalGroup (fiberOverGeometricPoint f s) x)
    (hsp : IsSpecializationMap f s' s x' x sp) (V : FiniteEtaleOver X)
    (γ : EtaleFundamentalGroup (fiberOverGeometricPoint f s') x')
    (hσ : ∀ z : finiteEtaleFiber x ((finiteEtaleBaseChange (pullback.fst f s.hom)).obj V),
      ((sp γ).asIso.app _).hom z = z) :
    ∀ z : finiteEtaleFiber x' ((finiteEtaleBaseChange (pullback.fst f s'.hom)).obj V),
      (γ.asIso.app _).hom z = z := by
  simp only [IsSpecializationMap] at hsp
  obtain ⟨R, hR, hl, hu, _, p', hp', p, hp, _, hconn, _, t, ht⟩ := hsp
  let := hR
  let := hl
  let := hu
  let g : Spec (.of R) ⟶ S :=
    Spec.map (CommRingCat.ofHom
      (algebraMap (S.presheaf.stalk (s.hom (closedPoint s.residueField))) R)) ≫
      S.fromSpecStalk (s.hom (closedPoint s.residueField))
  let j := pullback.fst f g
  let i' := fiberOverGeometricPointMap f s' g p' hp'
  let i := fiberOverGeometricPointMap f s g p hp
  have : ConnectedSpace ↥(pullback f g) := hconn
  have hs := (fixes_comp_iff i j (pullback.fst f s.hom) (pullback.lift_fst _ _ _).symm V
    (sp γ)).mp hσ
  refine (fixes_comp_iff i' j (pullback.fst f s'.hom) (pullback.lift_fst _ _ _).symm V γ).mpr ?_
  rw [ht] at hs
  intro z
  apply (ConcreteCategory.bijective_of_isIso
    (t.hom.app ((finiteEtaleBaseChange j).obj V))).injective
  exact (etaleFundamentalGroupMulEquiv_app_apply t (etaleFundamentalGroupMap i' x' γ)
    ((finiteEtaleBaseChange j).obj V) z).symm.trans (hs _)

/-- **Specialization of detection.** Surjectivity of proper flat specialization
with geometrically reduced special fibre allows one common cover to handle
every residue characteristic, including exponents divisible by it. -/
theorem of_specializes (f : X ⟶ S) [IsProper f] [Flat f] [GeometricallyConnected f]
    (s' s : GeometricPoint S)
    (hspec : s'.hom (closedPoint s'.residueField) ⤳ s.hom (closedPoint s.residueField))
    (hred : GeometricallyReduced
      (f.fiberToSpecResidueField (s.hom (closedPoint s.residueField))))
    (x' : GeometricPoint (fiberOverGeometricPoint f s'))
    (x : GeometricPoint (fiberOverGeometricPoint f s))
    {V : FiniteEtaleOver X} {n : ℕ}
    (h : DetectsAbelianQuotients ((finiteEtaleBaseChange (pullback.fst f s'.hom)).obj V) x' n) :
    DetectsAbelianQuotients ((finiteEtaleBaseChange (pullback.fst f s.hom)).obj V) x n := by
  obtain ⟨sp, hsp⟩ := exists_continuousMonoidHom_isSpecializationMap f s' s hspec x' x
  have hsur := surjective_isSpecializationMap_of_isProper_of_flat f s' s hred x' x sp hsp
  intro σ hσ A _ _ _ _ hA χ
  obtain ⟨γ, rfl⟩ := hsur σ
  exact h γ (fixes_of_isSpecializationMap f s' s x' x sp hsp V γ hσ) A hA (χ.comp sp)

end DetectsAbelianQuotients

end AlgebraicGeometry.FiniteEtaleOver
