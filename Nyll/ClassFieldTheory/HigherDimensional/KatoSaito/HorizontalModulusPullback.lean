/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.KatoSaito.BoundaryPower

/-! # Restricting a global modulus along a compactified curve

If the open on the curve is the full inverse image of the ambient open,
a modulus on the curve can be pushed forward to a modulus on the ambient
scheme. This gives cofinality by adjunction without any flatness assumption.
-/

@[expose] public section

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory

namespace HigherDimensionalClassFieldTheory.KatoSaito

variable {X Y Z : Scheme.{u}} (U : X.Opens) (V : Y.Opens)
    (g : Y ⟶ X) (hg : g ⁻¹ᵁ U = V)

/-- Restriction of an admissible modulus to a curve or any scheme over the pair. -/
def curveModulus (I : Modulus U) : Modulus V := by
  refine ⟨I.val.comap g, (isModulus_iff V _).mpr ?_⟩
  intro y hy
  rw [Scheme.IdealSheafData.support_comap]
  exact (isModulus_iff U _).mp I.property (g y) ((g.mem_preimage).mp (hg.symm ▸ hy))

theorem curveModulus_val (I : Modulus U) :
    (curveModulus U V g hg I).val = I.val.comap g := rfl

theorem curveModulus_mono : Monotone (curveModulus U V g hg) :=
  fun _ _ h => Scheme.IdealSheafData.comap_mono g h

theorem curveModulus_comp (W : Z.Opens) (s : Z ⟶ Y) (hs : s ⁻¹ᵁ V = W)
    (I : Modulus U) :
    curveModulus V W s hs (curveModulus U V g hg I) =
      curveModulus U W (s ≫ g) (by
        change s ⁻¹ᵁ g ⁻¹ᵁ U = W
        rw [hg, hs]) I :=
  Subtype.ext (Scheme.IdealSheafData.comap_comp I.val s g).symm

theorem curveModulus_boundaryPower_support (n : ℕ) :
    (curveModulus U V g hg (boundaryPower U n)).val.support = V.compl := by
  rw [curveModulus_val, Scheme.IdealSheafData.support_comap, ← hg]
  rfl

variable [QuasiCompact g]

/-- Scheme-theoretic image of a modulus on the completed curve. -/
def imageModulus (J : Modulus V) : Modulus U := by
  have hs : (J.val.map g).support ≤ U.compl := by
    rw [Scheme.IdealSheafData.support_map, TopologicalSpace.Closeds.closure_le]
    rintro _ ⟨y, hy, rfl⟩ h
    exact (isModulus_iff V _).mp J.property y (hg ▸ g.mem_preimage.mpr h) hy
  exact ⟨J.val.map g, (isModulus_iff U _).mpr fun x hx h => hs h hx⟩

theorem curveModulus_gc :
    GaloisConnection (curveModulus U V g hg) (imageModulus U V g hg) :=
  fun I J => (Scheme.IdealSheafData.map_gc g) I.val J.val

/-- One ambient modulus realizes any prescribed bound along the curve. -/
theorem curveModulus_cofinal (J : Modulus V) :
    ∃ I : Modulus U, curveModulus U V g hg I ≤ J :=
  ⟨_, (curveModulus_gc U V g hg).l_u_le J⟩

/-- Global boundary powers are cofinal on any one curve. -/
theorem curveModulus_boundaryPower_cofinal [IsNoetherian X] (J : Modulus V) :
    ∃ n, curveModulus U V g hg (boundaryPower U n) ≤ J := by
  obtain ⟨n, hn⟩ := boundaryPower_cofinal U (imageModulus U V g hg J)
  exact ⟨n, ((curveModulus_gc U V g hg) _ _).mpr hn⟩

end HigherDimensionalClassFieldTheory.KatoSaito
