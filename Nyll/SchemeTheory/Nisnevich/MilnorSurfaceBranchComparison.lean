/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceModulus
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceBranchQuotient
public import Nyll.SchemeTheory.Nisnevich.PuncturedCurve

/-! # Comparing the interior terms of a puncture with the algebraic branches -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry.Scheme TopologicalSpace Stacks.Chow
open AlgebraicGeometry.Scheme.Nisnevich AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
open scoped DirectSum

namespace AlgebraicGeometry.RingMilnor.Surface

attribute [local instance] IsRegularLocalRing.isDomain IsRegularLocalRing.uniqueFactorizationMonoid

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] (hdim : ringKrullDim R = 2)
    (I : (Spec (.of R)).IdealSheafData)

local notation "Y" => puncturedSpectrum R
local notation "j" => puncturedSpectrumInclusion R
local notation "M" => I.comap (j)
local notation "J" => modulusIdeal I

/-- Identify the interior closed points with the prime divisors outside the boundary. -/
def puncturedInteriorPrimeEquiv : Interior (M) ≃ InteriorPrime (J) where
  toFun x := ⟨puncturedPointEquiv hdim x.val,
    (punctured_mem_support_iff hdim I x.val).not.mp x.property⟩
  invFun p := ⟨(puncturedPointEquiv hdim).symm p.val,
    (punctured_mem_support_iff hdim I _).not.mpr p.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Rational functions on the branches are precisely the interior Milnor summands. -/
def puncturedInteriorEquiv : InteriorTerms (M) 1 ≃+ BranchTerms (J) :=
  (DirectSum.equivCongrLeft (β := fun x : Interior (M) => K ((Y).residueField x.val.val) 1)
    (puncturedInteriorPrimeEquiv hdim I)).trans
      (DirectSum.congrAddEquiv fun p =>
        puncturedBranchEquiv hdim ((puncturedInteriorPrimeEquiv hdim I).symm p).val)

theorem puncturedInteriorEquiv_apply (x : Interior (M)) (b : InteriorTerms (M) 1) :
    puncturedInteriorEquiv hdim I b (puncturedInteriorPrimeEquiv hdim I x) =
      puncturedBranchEquiv hdim x.val (b x) := rfl

variable [IsIntegral (puncturedSpectrum R)]

include hdim in
theorem punctured_mem_boundaryDiagonal_iff (a : K (Y).functionField 2) :
    a ∈ (boundaryDiagonal (M) 1).ker ↔
      puncturedFunctionEquiv R a ∈ (modulusMap (J) 2).ker := by
  rw [mem_boundaryDiagonal_ker_iff, mem_modulusMap_ker_iff]
  constructor
  · intro h p hp
    obtain ⟨x, rfl⟩ := (puncturedPointEquiv hdim).surjective p
    exact (punctured_mem_fractionCongruence_iff hdim I x a).mp
      (h ⟨x, (punctured_mem_support_iff hdim I x).mpr hp⟩)
  · intro h x
    exact (punctured_mem_fractionCongruence_iff hdim I x.val a).mpr
      (h _ ((punctured_mem_support_iff hdim I x.val).mp x.property))

variable [IsNoetherian (puncturedSpectrum R)] [IsNormal (puncturedSpectrum R)]

local notation "hd" => height_generic_punctured R hdim

theorem puncturedInteriorEquiv_residues (a : K (Y).functionField 2) :
    puncturedInteriorEquiv hdim I (interiorResidues (hd) (M) 1 a) =
      restrictResidues (J) (residues R (puncturedFunctionEquiv R a)) := by
  apply DirectSum.ext
  intro p
  obtain ⟨x, rfl⟩ := (puncturedInteriorPrimeEquiv hdim I).surjective p
  rw [puncturedInteriorEquiv_apply, interiorResidues_apply]
  exact puncturedBranchEquiv_stalkResidue hdim x.val a

theorem puncturedInteriorEquiv_relations :
    (interiorRelations (hd) (M) 1).map (puncturedInteriorEquiv hdim I).toAddMonoidHom =
      branchRelations (J) := by
  apply le_antisymm
  · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨puncturedFunctionEquiv R a, (punctured_mem_boundaryDiagonal_iff hdim I a).mp ha,
      (puncturedInteriorEquiv_residues hdim I a).symm⟩
  · rintro _ ⟨b, hb, rfl⟩
    obtain ⟨a, rfl⟩ := (puncturedFunctionEquiv R).surjective b
    exact ⟨_, ⟨a, (punctured_mem_boundaryDiagonal_iff hdim I a).mpr hb, rfl⟩,
      puncturedInteriorEquiv_residues hdim I a⟩

/-- The interior presentation on the puncture written solely with data of the local ring. -/
def puncturedBranchQuotientEquiv :
    (InteriorTerms (M) 1 ⧸ interiorRelations (hd) (M) 1) ≃+
      BranchTerms (J) ⧸ branchRelations (J) :=
  QuotientAddGroup.congr _ _ (puncturedInteriorEquiv hdim I)
    (puncturedInteriorEquiv_relations hdim I)

@[simp]
theorem puncturedBranchQuotientEquiv_mk (b : InteriorTerms (M) 1) :
    puncturedBranchQuotientEquiv hdim I (QuotientAddGroup.mk b) =
      QuotientAddGroup.mk (puncturedInteriorEquiv hdim I b) := rfl

end AlgebraicGeometry.RingMilnor.Surface
