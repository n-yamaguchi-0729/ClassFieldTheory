/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Reciprocity.Image

/-! # The arithmetic fibre product for unramified reciprocity -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory ProCGroups.Abelian TopologicalSpace
open AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ClassFormation LocalClassFieldTheory

namespace HigherDimensionalClassFieldTheory

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k)) [IsProper p]
    (z : Spec (.of Ω) ⟶ X)

local notation "κ" => AlgebraicClosure k
local notation "G" => TopologicalAbelianization π₁ᵉᵗ(z)
local notation "ρ" => AddMonoidHom.toMultiplicativeLeft (reciprocity p z)
local notation "d" => AddMonoidHom.toMultiplicative (ChowZero.degree p)

/-- The actual fibre product with the discrete group of integer degrees.
The group and the Galois group need not live in the same universe. -/
def arithmeticFiber : Subgroup (G × Multiplicative ℤ) :=
  ((abelianArithmetic k κ p z).toMonoidHom.comp (MonoidHom.fst _ _)).eqLocus
    ((frobeniusPowers k).comp (MonoidHom.snd _ _))

/-- The two coordinates in the fibre product are reciprocity and the original degree. -/
def arithmeticPair : Multiplicative (ChowZero p) →* arithmeticFiber p z :=
  ((ρ).prod d).codRestrict (arithmeticFiber p z) fun a ↦
    (profiniteDegree_eq_intCast p z (ρ a) (d a).toAdd).mp
      (profiniteDegree_reciprocity p z a.toAdd)

omit [IsIntegral X] [IsProper p] in
/-- The defining condition on the two coordinates. -/
theorem mem_arithmeticFiber (a : G × Multiplicative ℤ) :
    a ∈ arithmeticFiber p z ↔ abelianArithmetic k κ p z a.1 = frobeniusPowers k a.2 :=
  Iff.rfl

/-- The arithmetic pair is an isomorphism as soon as the image is dense,
the degree-zero part is finite and reciprocity is injective. -/
def arithmeticPairEquiv [Finite (ChowZero.degree p).ker] (hd : DenseRange ρ)
    (hi : Function.Injective (reciprocity p z)) :
    Multiplicative (ChowZero p) ≃* arithmeticFiber p z := by
  refine MulEquiv.ofBijective (arithmeticPair p z) ⟨?_, ?_⟩
  · intro a b h
    have he : ρ a = ρ b := congrArg (fun x : arithmeticFiber p z ↦ x.val.1) h
    exact Multiplicative.ext (hi (Additive.toMul.injective he))
  · rintro ⟨⟨g, n⟩, hn⟩
    obtain ⟨a, ha, hg⟩ := (exists_reciprocity_iff p z hd g n.toAdd).mpr hn
    exact ⟨Multiplicative.ofAdd a, Subtype.ext (Prod.ext hg (Multiplicative.ext ha))⟩

/-- The equivalence in these coordinates acts on a class by the two original maps. -/
theorem arithmeticPairEquiv_apply [Finite (ChowZero.degree p).ker] (hd : DenseRange ρ)
    (hi : Function.Injective (reciprocity p z)) (a : ChowZero p) :
    (arithmeticPairEquiv p z hd hi (Multiplicative.ofAdd a)).val =
      ((reciprocity p z a).toMul, Multiplicative.ofAdd (ChowZero.degree p a)) :=
  rfl

end HigherDimensionalClassFieldTheory
