/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GeometricFiber.BoundedAbelianMonodromy
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianTrivialization
public import Nyll.SchemeTheory.FiniteEtale.UniformBoundedAbelianCover

/-! # Simultaneous trivialization of bounded abelian quotients

A Galois cover representing the fibre of the detecting cover upgrades a
statement about the kernel of the permutation action to a statement about
each individual stabilizer. In particular, restriction to any connected
component of the cover kills all the indicated quotients.
-/

public section

universe u

open CategoryTheory PreGaloisCategory TopologicalSpace
open scoped FintypeCatDiscrete

namespace AlgebraicGeometry.FiniteEtale

variable {X S : Scheme.{u}}

/-- A Galois cover of the total space killing all finite abelian quotients
of the prescribed exponent on every geometric fibre over one open set. -/
theorem exists_uniform_trivializer_of_generic [IsIntegral S] (f : X ⟶ S) [IsProper f]
    [Smooth f] [GeometricallyConnected f] (n : ℕ) (x : GeometricPoint (geometricGenericFibre f))
    (V : FiniteEtaleOver (geometricGenericFibre f)) (hV : V.DetectsAbelianQuotients x n) :
    ∃ U : S.Opens, genericPoint S ∈ U ∧ IsAffineOpen U ∧
      ∃ (_ : ConnectedSpace ↥(Limits.pullback U.ι f)) (W : FiniteEtale (Limits.pullback U.ι f)),
        IsGalois W ∧ ∀ s : GeometricPoint U.toScheme,
          TrivializesAbelianQuotients
            ((pullback (Limits.pullback.fst (Limits.pullback.fst U.ι f) s.hom)).obj W) n := by
  obtain ⟨U, hU, ha, Z, hZ⟩ :=
    FiniteEtaleOver.DetectsAbelianQuotients.exists_uniform_cover f n x V hV
  have : Nonempty U.toScheme := ⟨⟨genericPoint S, hU⟩⟩
  have : IrreducibleSpace U.toScheme := U.ι.isOpenEmbedding.irreducibleSpace
  have hconn : ConnectedSpace ↥(Limits.pullback U.ι f) := inferInstance
  let Z' := (equivStacks _).inverse.obj Z
  obtain ⟨W, hW, hw⟩ := exists_galois_representative_on_pullbacks Z'
  refine ⟨U, hU, ha, hconn, W, hW, ?_⟩
  intro s y w σ hσ
  let i := Limits.pullback.fst (Limits.pullback.fst U.ι f) s.hom
  apply (detectsAbelianQuotients_iff y _ n).mp (hZ s y) σ
  intro z
  obtain ⟨j, hj⟩ := hw i y w z
  rw [← hj]
  exact (mulAction_naturality (fiber y.hom) σ ((pullback i).map j) w).trans
    (congrArg ((fiber y.hom).map ((pullback i).map j)) hσ)

end AlgebraicGeometry.FiniteEtale
