/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.ProperCurveQuotients
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianTrivialization
public import Nyll.EtaleFundamentalGroups.GeometricFiber.BoundedAbelianMonodromy
public import Nyll.SchemeTheory.FiniteEtale.UniformBoundedCover
public import Nyll.EtaleFundamentalGroups.GaloisCovers.OpenNormalUniverse
import Nyll.ProCGroups.Profinite.BoundedQuotients
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.Regular

/-! # Uniform trivialization of bounded covers of proper smooth curves -/

@[expose] public section

universe u

open CategoryTheory PreGaloisCategory TopologicalSpace
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X S : Scheme.{u}}

/-- Every stabilizer is contained in every kernel of a map to a finite
group of the specified size. No abelian hypothesis is required. -/
def TrivializesBoundedQuotients (V : FiniteEtale X) (n : ℕ) : Prop :=
  ∀ (x : GeometricPoint X) (z : (fiber x.hom).obj V) (σ : π₁ᵉᵗ(x.hom)), σ • z = z →
    ∀ (A : Type (u + 1)) [Group A] [Finite A] [TopologicalSpace A] [DiscreteTopology A],
      Nat.card A ≤ n → ∀ χ : π₁ᵉᵗ(x.hom) →ₜ* A, χ σ = 1

section

variable [ConnectedSpace X] (x : GeometricPoint X)

/-- Transport the detection property to the permutation action of the
fundamental group on an object of `FiniteEtale`. -/
theorem detectsBoundedQuotients_iff (V : FiniteEtaleOver X) (n : ℕ) :
    V.DetectsBoundedQuotients x n ↔
    ∀ σ : Aut (fiber x.hom),
      (∀ z : (fiber x.hom).obj ((equivStacks X).inverse.obj V), σ • z = z) →
      ∀ (A : Type (u + 1)) [Group A] [Finite A] [TopologicalSpace A] [DiscreteTopology A],
        Nat.card A ≤ n → ∀ χ : Aut (fiber x.hom) →ₜ* A, χ σ = 1 := by
  let e := fundamentalGroupStacksEquiv x
  constructor
  · intro h σ hσ A _ _ _ _ hA χ
    obtain ⟨τ, rfl⟩ := e.surjective σ
    exact h τ ((fundamentalGroupStacksEquiv_fixes_iff x V τ).mpr hσ) A hA
      (χ.comp (ContinuousMonoidHom.ofClass e))
  intro h σ hσ A _ _ _ _ hA χ
  have ht := h (e σ) ((fundamentalGroupStacksEquiv_fixes_iff x V σ).mp hσ) A hA
    (χ.comp (ContinuousMonoidHom.ofClass e.symm))
  change χ (e.symm (e σ)) = 1 at ht
  rwa [e.symm_apply_apply] at ht

/-- Realize the common kernel by a Galois object of the finite étale category. -/
theorem exists_cover_detectsBoundedQuotients (n : ℕ)
    (h : Set.Finite {N : OpenNormalSubgroup π₁ᵉᵗ(x.hom) | N.toSubgroup.index ≤ n}) :
    ∃ V : FiniteEtaleOver X, V.DetectsBoundedQuotients x n := by
  obtain ⟨U, hU⟩ :=
    ProCGroups.exists_openNormal_le_ker_of_finite_bounded_quotients.{u+1,u+1} n h
  obtain ⟨Y, _, y, hy⟩ := exists_galois_object_point_stabilizer_eq_any_universe
    (C := FiniteEtale X) (fiber x.hom) U
  refine ⟨(equivStacks X).functor.obj Y, (detectsBoundedQuotients_iff x _ n).mpr ?_⟩
  intro σ hσ A _ _ _ _ hA χ
  apply MonoidHom.mem_ker.mp
  apply hU A hA χ
  rw [← hy]
  exact hσ y

end

/-- A Galois cover of the total space killing all finite quotients
of the prescribed order on every geometric fibre over one open set. -/
theorem exists_uniform_bounded_trivializer_of_generic [IsIntegral S] (f : X ⟶ S) [IsProper f]
    [Smooth f] [GeometricallyConnected f] (n : ℕ) (x : GeometricPoint (geometricGenericFibre f))
    (V : FiniteEtaleOver (geometricGenericFibre f)) (hV : V.DetectsBoundedQuotients x n) :
    ∃ U : S.Opens, genericPoint S ∈ U ∧ IsAffineOpen U ∧
      ∃ (_ : ConnectedSpace ↥(Limits.pullback U.ι f)) (W : FiniteEtale (Limits.pullback U.ι f)),
        IsGalois W ∧ ∀ s : GeometricPoint U.toScheme,
          TrivializesBoundedQuotients
            ((pullback (Limits.pullback.fst (Limits.pullback.fst U.ι f) s.hom)).obj W) n := by
  obtain ⟨U, hU, ha, Z, hZ⟩ :=
    FiniteEtaleOver.DetectsBoundedQuotients.exists_uniform_cover f n x V hV
  have : Nonempty U.toScheme := ⟨⟨genericPoint S, hU⟩⟩
  have : IrreducibleSpace U.toScheme := U.ι.isOpenEmbedding.irreducibleSpace
  have hconn : ConnectedSpace ↥(Limits.pullback U.ι f) := inferInstance
  let Z' := (equivStacks _).inverse.obj Z
  obtain ⟨W, hW, hw⟩ := exists_galois_representative_on_pullbacks Z'
  refine ⟨U, hU, ha, hconn, W, hW, ?_⟩
  intro s y w σ hσ
  let i := Limits.pullback.fst (Limits.pullback.fst U.ι f) s.hom
  apply (detectsBoundedQuotients_iff y _ n).mp (hZ s y) σ
  intro z
  obtain ⟨j, hj⟩ := hw i y w z
  rw [← hj]
  exact (mulAction_naturality (fiber y.hom) σ ((pullback i).map j) w).trans
    (congrArg ((fiber y.hom).map ((pullback i).map j)) hσ)

/-- A single Galois cover over a dense open of the base kills all quotients
of order at most `n` on every geometric fibre, even in wild characteristic. -/
theorem exists_uniform_bounded_trivializer_of_proper_smooth_curve
    {S X : Scheme.{u}} [IsIntegral S] (f : X ⟶ S) [IsProper f]
    [SmoothOfRelativeDimension 1 f] [GeometricallyConnected f] (n : ℕ) :
    ∃ U : S.Opens, genericPoint S ∈ U ∧ IsAffineOpen U ∧
      ∃ (_ : ConnectedSpace ↥(Limits.pullback U.ι f)) (W : FiniteEtale (Limits.pullback U.ι f)),
        IsGalois W ∧ ∀ s : GeometricPoint U.toScheme,
          TrivializesBoundedQuotients
            ((pullback (Limits.pullback.fst (Limits.pullback.fst U.ι f) s.hom)).obj W) n := by
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  let p := Limits.pullback.fst (S.fromSpecStalk (genericPoint S)) f
  let b := algebraicClosureGeometricPoint S.functionField (AlgebraicClosure S.functionField)
  let q : geometricGenericFibre f ⟶ Spec (.of b.residueField) := Limits.pullback.snd p b.hom
  have : SmoothOfRelativeDimension 1 q := inferInstanceAs
    (SmoothOfRelativeDimension 1 (Limits.pullback.snd p b.hom))
  have : Smooth q := SmoothOfRelativeDimension.smooth 1 q
  have := isIntegral_of_smooth_of_preconnectedSpace q
  have := isNormal_of_isRegular _ (isRegular_of_smooth_over_field q)
  have : IsCurve b.residueField q :=
    { toIsIntegral := inferInstance
      topologicalKrullDim_eq_one := topologicalKrullDim_eq_of_smoothOfRelativeDimension q 1 }
  let x := (geometricGenericFibre f).algClosedPoint (Classical.arbitrary _)
  obtain ⟨V, hV⟩ := exists_cover_detectsBoundedQuotients x n
    (finite_bounded_quotients_of_proper_curve q x.hom n)
  exact exists_uniform_bounded_trivializer_of_generic f n x V hV

end AlgebraicGeometry.FiniteEtale
