/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.ClosedPoint
public import Nyll.EtaleFundamentalGroups.GeometricFiber.AbelianComposition

/-! # Arithmetic normalization on the spectrum of a finite field -/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

variable {k : Type u} [Field k] [Finite k]

/-- A point defined over a field of the same cardinality as its residue field
contributes the Frobenius of the corresponding closed point, without a power. -/
theorem closedPointFrobenius_of_card {X : Scheme.{u}} [IsIntegral X]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X)
    (x : closedPoints X) [Finite (X.residueField x.val)]
    (a : X.residueField x.val ⟶ .of k) (h : Nat.card (X.residueField x.val) = Nat.card k) :
    fieldPointFrobenius z (E := k) (Spec.map a ≫ X.fromSpecResidueField x.val) =
      closedPointFrobenius z x := by
  let := a.hom.toAlgebra
  let := Fintype.ofFinite k
  have hk : 1 < Nat.card k := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.one_lt_card
  have hm : Module.Finite (X.residueField x.val) k := Module.Finite.of_finite
  have hd : Module.finrank (X.residueField x.val) k = 1 := by
    apply (Nat.pow_right_inj hk).mp
    rw [pow_one]
    exact ((congrArg (· ^ Module.finrank (X.residueField x.val) k) h).symm.trans
      Module.natCard_eq_pow_finrank.symm)
  rw [closedPointFrobenius_power z x (F := k) a, hd, pow_one]

/-- On a one-point spectrum, the closed point and the rational point give
the same arithmetic Frobenius at any geometric base point. -/
theorem closedPointFrobenius_spec {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ Spec (.of k)) (x : closedPoints (Spec (.of k)))
    [Finite ((Spec (.of k)).residueField x.val)] :
    closedPointFrobenius z x = fieldPointFrobenius z (E := k) (𝟙 _) := by
  let e := Scheme.SpecToEquivOfField k (Spec (.of k))
  obtain ⟨⟨t, a⟩, ha⟩ := e.symm.surjective (𝟙 _)
  have ht : t = x.val := Subsingleton.elim _ _
  subst t
  have hc := Nat.card_congr
    (Scheme.Spec.residueFieldIsoOfField x.val).commRingCatIsoToRingEquiv.toEquiv
  exact (closedPointFrobenius_of_card z x a hc).symm.trans
    (congrArg (fieldPointFrobenius z (E := k)) ha)

/-- The arithmetic convention agrees with the actual Galois action on the fibre
functor of a finite field. -/
theorem fieldPointFrobenius_id (κ : Type u) [Field κ] [Algebra k κ]
    [IsSepClosure k κ] [IsSepClosed κ] :
    let := Fintype.ofFinite k
    fieldPointFrobenius (ξ k κ) (E := k) (𝟙 _) =
      TopologicalAbelianization.mk _ (suppliedGaloisEquivFundamentalGroup k κ
        (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)) := by
  intro fin
  let t := (nonempty_fiber_iso (ξ k κ ≫ 𝟙 _) (ξ k κ)).some
  let σ := suppliedGaloisEquivFundamentalGroup k κ
    (FiniteField.frobeniusAlgEquivOfAlgebraic k κ)
  rw [fieldPointFrobenius_eq _ _ κ t]
  exact (abelianFundamentalGroupHom_mk (ξ k κ) (𝟙 _) (ξ k κ) t σ).symm.trans
    (DFunLike.congr_fun (abelianFundamentalGroupHom_id (ξ k κ))
      (TopologicalAbelianization.mk _ σ))

end AlgebraicGeometry.FiniteEtale
