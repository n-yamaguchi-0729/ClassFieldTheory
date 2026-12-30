/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.IntegralProjective
public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.OpenSubgroups
public import Nyll.EtaleFundamentalGroups.GaloisCovers.AbelianClassification
public import Nyll.SchemeTheory.Morphisms.FiniteProjective
import Nyll.EtaleFundamentalGroups.FiniteEtale.Connected
import Nyll.SchemeTheory.LocalGeometry.IntegralSmooth
import Nyll.SchemeTheory.Normalization.FiniteSeparable

/-! # The existence theorem for unramified abelian covers -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale

namespace HigherDimensionalClassFieldTheory

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of k)) [IsProper p]

/-- The subgroup of classes obtained by pushing zero-cycles down the cover. -/
def normSubgroup (W : FiniteEtale X) : AddSubgroup (ChowZero p) :=
  (ChowZero.push (W.hom ≫ p) p W.hom rfl).range

variable [IsIntegral X] [Smooth p] (hp : IsProjectiveMorphism p)

include hp

/-- Every subgroup of finite index in the Chow group is the norm subgroup
of a connected abelian Galois cover. The deck group is isomorphic to the
specified quotient, including when the cover has new constants. -/
theorem exists_abelianCover_of_finite_index (N : AddSubgroup (ChowZero p))
    [Finite (ChowZero p ⧸ N)] :
    ∃ (W : FiniteEtale X) (_ : IsGalois W) (_ : IsMulCommutative (Aut W)),
      normSubgroup p W = N ∧ Nonempty (Aut W ≃* Multiplicative (ChowZero p ⧸ N)) := by
  let x := X.genericExtensionMorphism (AlgebraicClosure X.functionField)
  have h := isClassFieldTheory_integral p hp x
  let T := Multiplicative (ChowZero p ⧸ N)
  have : Finite T := Finite.of_injective Multiplicative.toAdd Multiplicative.toAdd.injective
  let : TopologicalSpace T := ⊥
  have : DiscreteTopology T := ⟨rfl⟩
  let f := quotientOfCompletion h.completionEquiv N
  obtain ⟨W, hW, hcomm, y, _, he, e⟩ :=
    exists_abelianCover_of_surjective x T f (quotientOfCompletion_surjective h.completionEquiv N)
  have : ConnectedSpace W.left := connectedSpace_left_of_isConnected W
  have : ConnectedSpace ((𝟭 Scheme).obj W.left) := inferInstanceAs (ConnectedSpace W.left)
  have : IsIntegral ((𝟭 Scheme).obj W.left) :=
    isIntegral_of_smooth_of_preconnectedSpace (W.hom ≫ p)
  have hq := isClassFieldTheory_integral (W.hom ≫ p) (hp.precomp_of_isFinite W.hom) y
  refine ⟨W, hW, hcomm, ?_, e⟩
  apply AddSubgroup.ext
  intro a
  rw [normSubgroup, h.mem_norm_iff hq.hasReciprocityImage W.hom rfl, he, MonoidHom.mem_ker]
  change quotientOfCompletion h.completionEquiv N (reciprocity p x a).toMul = 1 ↔ a ∈ N
  rw [← h.completionEquiv_apply, quotientOfCompletion_apply]
  exact QuotientAddGroup.eq_zero_iff a

/-- Each connected cover has finite norm index. -/
theorem finite_norm_quotient (W : FiniteEtale X) [ConnectedSpace W.left] :
    Finite (ChowZero p ⧸ normSubgroup p W) := by
  let x := X.genericExtensionMorphism (AlgebraicClosure X.functionField)
  have := (isClassFieldTheory_integral p hp x).finite
  have : Nonempty ((𝟭 Scheme).obj W.left) := inferInstanceAs (Nonempty W.left)
  exact ChowZero.finite_quotient_push (W.hom ≫ p) p W.hom rfl

end HigherDimensionalClassFieldTheory
