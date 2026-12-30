/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.QuotientTest
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianCoverRange

/-! # Simultaneous control of connectedness and kernel on test curves -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace
open ProCGroups.ProC ProCGroups.ProC.OpenNormalSubgroup ProCGroups.Abelian
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [IsIntegral X] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ X) (W : FiniteEtale X) [ConnectedSpace W.left]

/-- A finite quotient detecting connected pullback of the cover. On every
test scheme surjecting onto that quotient, the kernel maps into the image
of the abelianized fundamental group of the pullback. -/
theorem exists_pullback_kernel_test :
    ∃ N : OpenNormalSubgroup π₁ᵉᵗ(z),
      ∀ {C : Scheme.{u}} [IsIntegral C] (i : C ⟶ X),
        (∀ {L : Type u} [Field L] [IsSepClosed L] (w : Spec (.of L) ⟶ C)
          (s : fiber (w ≫ i) ≅ fiber z),
          Function.Surjective (pullbackQuotient (quotientProj N) i w s)) →
        let V := (pullback i).obj W
        ∃ _ : ConnectedSpace V.left,
        ∀ {L E : Type u} [Field L] [IsSepClosed L] [Field E] [IsSepClosed E]
          (w : Spec (.of L) ⟶ C) (s : fiber (w ≫ i) ≅ fiber z)
          (y : Spec (.of E) ⟶ V.left) (a : π₁ᵉᵗ(w)),
          pullbackQuotient (quotientProj N) i w s a = 1 →
          ∃ b, abelianFundamentalGroupHom (Y := C) y V.hom w b =
            TopologicalAbelianization.mk _ a := by
  let f : W.left ⟶ X := W.hom
  have : IsFiniteEtale f := W.prop
  obtain ⟨M, hM⟩ := exists_openNormal_connected_test f z
  let U (b : (fiber z).obj W) := {g : π₁ᵉᵗ(z) | g • b = b}
  have ho (b : (fiber z).obj W) : IsOpen (U b) := stabilizer_isOpen _ b
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_iInter_of_finite ho) (Set.mem_iInter.mpr (fun b ↦ one_smul _ b))
  refine ⟨M ⊓ N, ?_⟩
  intro C _ i hi
  let V := (pullback i).obj W
  have hV : ConnectedSpace V.left := by
    apply hM i
    intro L _ _ w s g
    obtain ⟨b, rfl⟩ := quotientProj_surjective M g
    obtain ⟨c, hc⟩ := hi w s (quotientProj (M ⊓ N) b)
    let d := s.conjAut (fundamentalGroupHom i w c)
    have hm : d / b ∈ (M ⊓ N).toSubgroup :=
      quotientProj_eq_quotientProj_iff.mp (show quotientProj (M ⊓ N) d = _ from hc)
    exact ⟨c, quotientProj_eq_quotientProj_iff.mpr hm.1⟩
  refine ⟨hV, ?_⟩
  intro L E _ _ _ _ w s y a ha
  let t := (nonempty_fiber_iso (X := C) (y ≫ V.hom) w).some
  let x := t.hom.app V (liftedFiberPointOverComposite V y)
  have hx : a ∈ MulAction.stabilizer π₁ᵉᵗ(w) x := by
    let e := (pullbackFiberIso i w).app W
    let v := e ≪≫ s.app W
    let d := s.conjAut (fundamentalGroupHom i w a)
    have hd : d ∈ (M ⊓ N).toSubgroup :=
      quotientProj_eq_one_iff.mp (show quotientProj (M ⊓ N) d = 1 from ha)
    have hv : d • v.hom x = v.hom x := Set.mem_iInter.mp (hN hd.2) (v.hom x)
    apply (ConcreteCategory.bijective_of_isIso v.hom).injective
    exact (congrArg (s.hom.app W) (pullbackFiberIso_hom_fundamentalGroupHom_apply i w a W x)).trans
      ((conjAut_smul_fiber s _ (e.hom x)).symm.trans hv)
  unfold x at hx
  rw [stabilizer_range_of_cover_path V y w t] at hx
  obtain ⟨b, rfl⟩ := hx
  exact ⟨TopologicalAbelianization.mk _ b, abelianFundamentalGroupHom_mk (Y := C) y V.hom w t b⟩

end AlgebraicGeometry.FiniteEtale
