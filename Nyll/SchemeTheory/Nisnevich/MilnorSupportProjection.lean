/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportCentre
public import Nyll.SchemeTheory.Nisnevich.FiniteBoundary

/-! # A single component of the boundary at finitely many points -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open Opposite TopologicalSpace CategoryTheory.Sheaf.Support

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U V : X.Etale}
    {G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}

open CategoryTheory.Limits

variable {x z : closedPoints X} {y : U.left} {A : U.left.Opens}
    {S : Finset (closedPoints X)} {n : ℕ}

theorem supportMap_zero_of_factor {W T : X.Etale}
    (f : V ⟶ U) (g : W ⟶ T) (i : V ⟶ W) (j : U ⟶ T)
    (e : i ≫ g = f ≫ j) (k : U ⟶ W) (hk : k ≫ g = j)
    (a : supported g G n) : supportMap G f g i j e n a = 0 := by
  let J := X.smallNisnevichTopology
  have he : pairMap J f g i j e = 0 := by
    apply (cancel_epi (quotient J f)).mp
    rw [quotient_pairMap, ← hk, Functor.map_comp, Category.assoc, comp_zero]
    exact (congrArg (fun l => (free J).map k ≫ l) (cokernel.condition ((free J).map g))).trans
      comp_zero
  exact (congrArg (fun l => pull l G n a) he).trans (pull_zero a)

theorem onFinite_empty (h : A ≤ U.hom ⁻¹ᵁ punctured S)
    (he : ∀ t : U.left, U.hom t ∈ punctured S) (a : FiniteSupportH G S n) :
    onFinite G U h n a = 0 := by
  have hi : Set.range U.hom ⊆ Set.range (punctured S).ι := by
    rw [Opens.range_ι]
    rintro _ ⟨t, rfl⟩
    exact he t
  let k : U ⟶ testObj (punctured S) :=
    MorphismProperty.Over.homMk (IsOpenImmersion.lift (punctured S).ι U.hom hi)
      (IsOpenImmersion.lift_fac _ _ _)
  exact supportMap_zero_of_factor _ _ _ _ (toOpen_top U h) k ((terminal_open X).hom_ext _ _) a

/-- Extract one closed point from the direct sum in the coniveau differential. -/
def projection (G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1})
    (x : closedPoints X) (n : ℕ) : ClosedSum G n →+ ClosedPointH G x n :=
  DFinsupp.evalAddMonoidHom (β := fun z => ClosedPointH G z n) x

theorem projection_pointIn (a : ClosedPointH G x n) :
    projection G x n (pointIn G x n a) = a := by
  classical
  exact DirectSum.of_eq_same (β := fun z => ClosedPointH G z n) x a

theorem projection_pointIn_of_ne (h : x ≠ z) (a : ClosedPointH G z n) :
    projection G x n (pointIn G z n a) = 0 := by
  classical
  exact DirectSum.of_eq_of_ne (β := fun z => ClosedPointH G z n) z x a h

/-- A neighbourhood avoiding the other points of a finite support sees
only the specified summand of the corresponding global class. -/
theorem onFinite_projection (h : A ≤ U.hom ⁻¹ᵁ punctured S)
    (hx : A ≤ U.hom ⁻¹ᵁ punctured {x})
    (he : ∀ z ∈ S, x ≠ z → ∀ t : U.left, U.hom t ≠ z.val) (a : FiniteSupportH G S n) :
    onFinite G U hx n (projection G x n (fromFinite G S n a)) = onFinite G U h n a := by
  have hh : ((onFinite G U hx n).comp (projection G x n)).comp (fromFinite G S n) =
      onFinite G U h n := by
    apply finiteSupport_ext
    intro z hz b
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, fromFinite_pointSupport]
    by_cases e : x = z
    · subst z
      rw [projection_pointIn]
      exact (onFinite_enlarge h (Finset.singleton_subset_iff.mpr hz) hx b).symm
    rw [projection_pointIn_of_ne e, map_zero]
    have hi : ∀ t : U.left, U.hom t ∈ punctured {z} := by
      intro t
      rw [mem_punctured]
      intro w hw
      rw [Finset.mem_singleton.mp hw]
      exact (he z hz e t).symm
    have hk : A ≤ U.hom ⁻¹ᵁ punctured {z} := fun t _ => hi t
    exact ((onFinite_enlarge h (Finset.singleton_subset_iff.mpr hz) hk b).trans
      (onFinite_empty hk hi b)).symm
  exact DFunLike.congr_fun hh a

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
