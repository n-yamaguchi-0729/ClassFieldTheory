/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormResidue
public import Nyll.SchemeTheory.Nisnevich.MilnorTameNaturality

/-! # Residue fields and tame residues under isomorphisms -/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open IsLocalRing Stacks.Chow

namespace ResidueEquiv

variable {A B F E : Type u} [CommRing A] [CommRing B] [Field F] [Field E]
    [Algebra A F] [Algebra B E] (e : A ≃+* B) (f : F ≃+* E)
    (h : (algebraMap B E).comp e.toRingHom = f.toRingHom.comp (algebraMap A F))

theorem residueField_square {U V : Type u} [CommRing U] [CommRing V]
    [IsLocalRing A] [IsLocalRing B] [IsLocalRing U] [IsLocalRing V]
    [Algebra A U] [Algebra B V] [IsLocalHom (algebraMap A U)] [IsLocalHom (algebraMap B V)]
    (g : U ≃+* V) (hg : ∀ a, g (algebraMap A U a) = algebraMap B V (e a)) :
    (algebraMap (ResidueField B) (ResidueField V)).comp (ResidueField.mapEquiv e).toRingHom =
      (ResidueField.mapEquiv g).toRingHom.comp (algebraMap (ResidueField A) (ResidueField U)) := by
  apply RingHom.ext
  intro b
  obtain ⟨a, rfl⟩ := residue_surjective b
  exact congrArg (residue V) (hg a).symm

variable [IsDomain A] [IsDomain B] [IsDiscreteValuationRing A] [IsDiscreteValuationRing B]
    [IsFractionRing A F] [IsFractionRing B E] {n : ℕ}

include h in
theorem tame (a : K F (n + 1)) :
    map (ResidueField.mapEquiv e).toRingHom n (tameResidue A F n a) =
      tameResidue B E n (map f.toRingHom (n + 1) a) :=
  letI : IsLocalHom e.toRingHom := IsLocalHom.of_surjective _ e.surjective
  (DFunLike.congr_fun (tameResidue_naturality_of_unramified e.toRingHom f.toRingHom
    (fun z => (DFunLike.congr_fun h z).symm) (map_maximalIdeal_of_surjective _ e.surjective)
    n) a).symm

include h in
theorem dvr (d : ringKrullDim A = 1) (d' : ringKrullDim B = 1) (a : K F (n + 1)) :
    map (ResidueField.mapEquiv e).toRingHom n (oneDimResidue A F d n a) =
      oneDimResidue B E d' n (map f.toRingHom (n + 1) a) := by
  rw [oneDimResidue_eq_tameResidue, oneDimResidue_eq_tameResidue]
  exact tame e f h a

end ResidueEquiv

end AlgebraicGeometry.RingMilnor
