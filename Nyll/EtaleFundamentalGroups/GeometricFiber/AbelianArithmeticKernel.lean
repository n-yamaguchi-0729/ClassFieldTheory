/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianArithmetic
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianCoverDegree
public import Nyll.EtaleFundamentalGroups.GaloisCovers.FieldCoverQuotient
public import Nyll.ProCGroups.GroupTheory.FiniteIndexKernel
public import Mathlib.FieldTheory.Finite.GaloisField

/-! # Finiteness of the geometric kernel by descent -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {k K Ω Ω' : Type u} [Field k] [Finite k] [Field K] [Finite K]
    [Field Ω] [IsSepClosed Ω] [Field Ω'] [IsSepClosed Ω']
    {X Y : Scheme.{u}} [ConnectedSpace X] [ConnectedSpace Y]
    (p : X ⟶ Spec (.of k)) (x : Spec (.of Ω) ⟶ X)
    (q : Y ⟶ Spec (.of K)) (y : Spec (.of Ω') ⟶ Y)

local notation "A" => abelianArithmetic k (AlgebraicClosure k) p x
local notation "B" => abelianArithmetic K (AlgebraicClosure K) q y

/-- Passing to abelianizations does not destroy injectivity on the fundamental
groups of finite fields, since the target group is already abelian. -/
theorem abelianFundamentalGroupHom_injective_spec (k K : Type u)
    [Field k] [Finite k] [Field K] [Finite K] [Algebra k K] :
    Function.Injective (abelianFundamentalGroupHom (ξ K (AlgebraicClosure K))
      (ξ k K) (ξ k (AlgebraicClosure k))) := by
  let a := ξ K (AlgebraicClosure K)
  let b := ξ k (AlgebraicClosure k)
  have : Module.Finite k K := .of_finite
  have : ConnectedSpace (mk (ξ k K)).left :=
    (inferInstance : ConnectedSpace (Spec (.of K)))
  have hi : Function.Injective (fundamentalGroupHom (ξ k K) a) :=
    (fundamentalGroupHom_injective_and_index_eq_finrank (mk (ξ k K)) a).1
  have hm : Function.Injective (TopologicalAbelianization.mk π₁ᵉᵗ(b)) := by
    let e := suppliedGaloisEquivFundamentalGroup k (AlgebraicClosure k)
    intro u v h
    obtain ⟨σ, rfl⟩ := e.surjective u
    obtain ⟨τ, rfl⟩ := e.surjective v
    apply congrArg e
    apply (finiteFieldAbelianEquiv k (AlgebraicClosure k)).injective
    rw [finiteFieldAbelianEquiv_apply, finiteFieldAbelianEquiv_apply]
    exact h
  intro u v h
  obtain ⟨σ, rfl⟩ := TopologicalAbelianization.surjective_mk _ u
  obtain ⟨τ, rfl⟩ := TopologicalAbelianization.surjective_mk _ v
  let e := (nonempty_fiber_iso (a ≫ ξ k K) b).some
  rw [abelianFundamentalGroupHom_mk a _ b e, abelianFundamentalGroupHom_mk a _ b e] at h
  exact congrArg (TopologicalAbelianization.mk _) (hi (e.conjAut.injective (hm h)))

omit [ConnectedSpace X] in
/-- The kernel of the arithmetic projection is the kernel of the structure
morphism on abelianizations, expressed at the algebraic closure. -/
theorem abelianArithmetic_eq_one_iff
    (g : TopologicalAbelianization π₁ᵉᵗ(x)) :
    A g = 1 ↔ abelianFundamentalGroupHom x p (ξ k (AlgebraicClosure k)) g = 1 :=
  (map_eq_one_iff (finiteFieldAbelianEquiv k (AlgebraicClosure k)).symm
    (finiteFieldAbelianEquiv k (AlgebraicClosure k)).symm.injective)

omit [ConnectedSpace Y] in
/-- A morphism over an extension of finite fields takes a class into
the arithmetic kernel exactly when the class already belongs to it. -/
theorem abelianArithmetic_map_eq_one_iff [Algebra k K] (f : Y ⟶ X)
    (h : f ≫ p = q ≫ ξ k K) (g : TopologicalAbelianization π₁ᵉᵗ(y)) :
    A (abelianFundamentalGroupHom y f x g) = 1 ↔ B g = 1 := by
  rw [abelianArithmetic_eq_one_iff, abelianArithmetic_eq_one_iff]
  let a := ξ K (AlgebraicClosure K)
  let b := ξ k (AlgebraicClosure k)
  have he := abelianFundamentalGroupHom_comp y f x p b
  rw [h, ← abelianFundamentalGroupHom_comp y q a] at he
  change ((abelianFundamentalGroupHom x p b).comp (abelianFundamentalGroupHom y f x)) g = 1 ↔ _
  rw [he]
  exact map_eq_one_iff (abelianFundamentalGroupHom a (ξ k K) b)
    (abelianFundamentalGroupHom_injective_spec k K)

omit [ConnectedSpace Y] in
/-- Finiteness of the geometric part of the abelianized fundamental group
descends along a morphism whose image on abelianizations has finite index. -/
theorem finite_abelianArithmetic_ker_of_finiteIndex [Algebra k K] (f : Y ⟶ X)
    (h : f ≫ p = q ≫ ξ k K)
    (hi : (abelianFundamentalGroupHom y f x).toMonoidHom.range.FiniteIndex)
    (hf : Finite (B).toMonoidHom.ker) : Finite (A).toMonoidHom.ker := by
  let i := (abelianFundamentalGroupHom y f x).toMonoidHom
  have he : ((A).toMonoidHom.comp i).ker = (B).toMonoidHom.ker :=
    Subgroup.ext fun g ↦ abelianArithmetic_map_eq_one_iff p x q y f h g
  exact MonoidHom.finite_ker_of_finiteIndex_range _ i hi (he.symm ▸ hf)

/-- A connected finite étale cover with finite geometric abelian part
suffices. No choice of a second cover or a coprimality condition is needed. -/
theorem finite_abelianArithmetic_ker_of_finiteEtale [Algebra k K] (f : Y ⟶ X)
    [IsFiniteEtale f] (h : f ≫ p = q ≫ ξ k K)
    (hf : Finite (B).toMonoidHom.ker) : Finite (A).toMonoidHom.ker := by
  have hn := Scheme.Hom.one_le_finrank_map f (y (IsLocalRing.closedPoint Ω'))
  have hd := abelianFundamentalGroupHom_index_dvd_finrank y f x
  exact finite_abelianArithmetic_ker_of_finiteIndex p x q y f h
    ⟨fun he ↦ (Nat.ne_of_gt hn) (zero_dvd_iff.mp (he ▸ hd))⟩ hf

end AlgebraicGeometry.FiniteEtale
