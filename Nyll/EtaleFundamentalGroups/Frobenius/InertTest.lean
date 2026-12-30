/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ProCGroups.ProC.OpenNormalSubgroups.Basic
public import Nyll.EtaleFundamentalGroups.Frobenius.FiniteQuotient
public import Nyll.EtaleFundamentalGroups.Frobenius.Density
public import Nyll.EtaleFundamentalGroups.GaloisCategories.ConnectedActions
public import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected

/-! # A finite set of points testing connectedness of a pullback -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory TopologicalSpace ProCGroups.ProC
open scoped FintypeCatDiscrete
open ProCGroups.ProC.OpenNormalSubgroup

namespace AlgebraicGeometry.FiniteEtale

variable {X Y : Scheme.{u}} [IsIntegral X] [ConnectedSpace Y]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    {z : Spec (.of Ω) ⟶ X} (f : Y ⟶ X) [IsFiniteEtale f]

/-- A finite quotient suffices to ensure connectedness of the pullback,
uniformly in the source of the base change. -/
theorem exists_openNormal_connected_test (z : Spec (.of Ω) ⟶ X) :
    ∃ N : OpenNormalSubgroup π₁ᵉᵗ(z),
      ∀ {C : Scheme.{u}} [IsIntegral C] (i : C ⟶ X),
        (∀ {L : Type u} [Field L] [IsSepClosed L] (w : Spec (.of L) ⟶ C)
          (s : fiber (w ≫ i) ≅ fiber z),
          Function.Surjective (pullbackQuotient (quotientProj N) i w s)) →
        ConnectedSpace ↑(Limits.pullback f i) := by
  let A := FiniteEtale.mk f
  have : ConnectedSpace A.left := inferInstanceAs (ConnectedSpace Y)
  have := isConnected_of_connectedSpace_left A
  let W (b : (fiber z).obj A) := {g : π₁ᵉᵗ(z) | g • b = b}
  have ho (b : (fiber z).obj A) : IsOpen (W b) := stabilizer_isOpen _ b
  obtain ⟨N, hN⟩ := exists_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_iInter_of_finite ho) (Set.mem_iInter.mpr (fun b ↦ one_smul _ b))
  refine ⟨N, ?_⟩
  intro C _ i hi
  let δ := quotientProj N
  let y := C.genericExtensionMorphism (AlgebraicClosure C.functionField)
  let s := (nonempty_fiber_iso (y ≫ i) z).some
  let J := (pullback i).obj A
  let t := pullbackFiberIso i y
  let e := t.app A
  let v := e ≪≫ s.app A
  have : Nonempty ((fiber y).obj J) := ⟨v.inv (Classical.arbitrary _)⟩
  have : MulAction.IsPretransitive π₁ᵉᵗ(y) ((fiber y).obj J) := by
    constructor
    intro a b
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq π₁ᵉᵗ(z) (v.hom a) (v.hom b)
    obtain ⟨c, hc⟩ := hi y s (δ g)
    let d := s.conjAut (fundamentalGroupHom i y c)
    have hm : g⁻¹ * d ∈ N.toSubgroup :=
      (QuotientGroup.eq_one_iff _).mp (show δ (g⁻¹ * d) = 1 by
        rw [map_mul, map_inv, show δ d = δ g from hc, inv_mul_cancel])
    have hv : (g⁻¹ * d) • v.hom a = v.hom a := Set.mem_iInter.mp (hN hm) (v.hom a)
    rw [mul_smul, inv_smul_eq_iff] at hv
    refine ⟨c, (ConcreteCategory.bijective_of_isIso v.hom).injective ?_⟩
    let q := (functorToContActionCompIso (pullback i) t).app A
    have h := ConcreteCategory.congr_hom (q.hom.hom.comm c) a
    change e.hom (c • a) = fundamentalGroupHom i y c • e.hom a at h
    exact (congrArg (s.hom.app A) h).trans
      ((conjAut_smul_fiber s _ (e.hom a)).symm.trans (hv.trans hg))
  have : IsConnected J := FiberFunctor.isConnected_of_isPretransitive (fiber y) J
  have : ConnectedSpace ↑(Limits.pullback f i) := connectedSpace_left_of_isConnected J
  exact this

/-- For a connected finite étale cover, choose finitely many Frobenius
representatives of its monodromy group. Every integral test scheme lifting
the points with common degree prime to that group keeps the cover connected. -/
theorem exists_inert_test_set (hd : Dense (fieldFrobeniusElements z)) :
    ∃ (S : Set X) (m : ℕ), S.Finite ∧ 0 < m ∧
      ∀ {C : Scheme.{u}} [IsIntegral C] (i : C ⟶ X) {n : ℕ}, n.Coprime m →
        i.LiftsFiniteFieldPoints S n → ConnectedSpace ↑(Limits.pullback i f) := by
  obtain ⟨N, ht⟩ := exists_openNormal_connected_test f z
  obtain ⟨S, hS, hr⟩ := exists_finite_frobenius_representatives (quotientProj N) hd
    (quotientProj_surjective N)
  refine ⟨S, Nat.card (π₁ᵉᵗ(z) ⧸ N.toSubgroup), hS, Nat.card_pos, ?_⟩
  intro C _ i n hn hi
  have := ht i fun y s ↦ hr.surjective hn hi y s
  exact (Limits.pullbackSymmetry i f).hom.homeomorph.connectedSpace_iff.mpr inferInstance

end AlgebraicGeometry.FiniteEtale
