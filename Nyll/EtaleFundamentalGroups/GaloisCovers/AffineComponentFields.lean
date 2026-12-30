/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.GaloisCovers.ComponentFields
public import Nyll.EtaleFundamentalGroups.GaloisCovers.AffineFiberPoints
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! # Affine fibre algebras of Galois covers

A component over a field-valued point gives all factors, including when
the cover becomes disconnected after restricting to a curve.
-/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

variable {X T : Scheme.{u}} [ConnectedSpace X]

variable {K L Ω : Type u} [Field K] [Field L] [Field Ω]
    [Algebra K L] [Algebra K Ω]

local notation "iKL" => Spec.map (CommRingCat.ofHom (algebraMap K L))
local notation "iKΩ" => Spec.map (CommRingCat.ofHom (algebraMap K Ω))

open scoped TensorProduct

variable {Z : Scheme.{u}} {D B : Type u} [CommRing D] [CommRing B]
    [Algebra D B] [Algebra.Etale D B] [Module.Finite D B] [Algebra D K]

local notation "iDB" => Spec.map (CommRingCat.ofHom (algebraMap D B))
local notation "iDK" => Spec.map (CommRingCat.ofHom (algebraMap D K))

/-- If `Spec L` is a component of the fibre above the supplied `K`-point,
the fibre ring of any affine chart containing the point is a product of
copies of `L`. The chart may be taken in an ambient scheme. -/
theorem exists_pi_of_galois_component [FiniteDimensional K L] [Algebra.IsSeparable K L]
    (W : FiniteEtale X) [IsGalois W] (b : Spec (.of K) ⟶ X)
    (a : Spec (.of L) ⟶ W.left) (h : a ≫ W.hom = iKL ≫ b)
    [Mono (Limits.pullback.lift a iKL h)] (i : X ⟶ Z) [Mono i]
    (d : Spec (.of D) ⟶ Z) (j : Spec (.of B) ⟶ W.left) [Mono j]
    (hs : IsPullback j iDB (W.hom ≫ i) d) (hc : iDK ≫ d = b ≫ i) :
    ∃ (ι : Type u) (_ : Fintype ι), Nonempty (K ⊗[D] B ≃ₐ[K] (ι → L)) := by
  let u : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  apply exists_pi_of_affine_fibre_lifts D B K L (AlgebraicClosure K) u
  intro t ht
  have hy : (t ≫ j) ≫ W.hom =
      Spec.map (CommRingCat.ofHom (algebraMap K (AlgebraicClosure K))) ≫ b := by
    apply (cancel_mono i).mp
    rw [Category.assoc, Category.assoc, hs.w, ← Category.assoc, ht,
      Category.assoc, hc, Category.assoc]
  obtain ⟨z, hz, hu, hi⟩ := exists_separating_lift W b a h u (t ≫ j) hy
  have hsq : z ≫ W.hom ≫ i = (iKL ≫ iDK) ≫ d := by
    rw [← Category.assoc, hz, Category.assoc, Category.assoc, hc]
  let w := hs.lift z (iKL ≫ iDK) hsq
  have hw : w ≫ j = z := hs.lift_fst _ _ _
  refine ⟨w, hs.lift_snd _ _ _, ?_, ?_⟩
  · apply (cancel_mono j).mp
    rw [Category.assoc, hw, hu]
  · intro r s e
    apply hi
    rw [← hw, ← Category.assoc, ← Category.assoc, e]

end AlgebraicGeometry.FiniteEtale
