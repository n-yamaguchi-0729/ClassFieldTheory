/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceForget
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceLocalNatural

/-! # The kernel of relaxation on local Milnor cohomology

In positive weight, weakening the modulus induces a surjection on the
degree-two group with support at the closed point. The kernel consists
of the contributions from the new fractional congruences at the old
boundary primes of the puncture. -/

@[expose] public section

noncomputable section

universe u v w

open CategoryTheory CategoryTheory.Limits TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

section Transfer

variable {A B : Type u} {C D : Type v} {E : Type w}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D] [AddCommGroup E]
    (f : A →+ B) (g : C →+ D) (e : A ≃+ C) (e' : B ≃+ D)
    (he : ∀ a, e' (f a) = g (e a))

include he in
private theorem change_surjective (h : Function.Surjective g) : Function.Surjective f := by
  intro b
  obtain ⟨c, hc⟩ := h (e' b)
  refine ⟨e.symm c, e'.injective ?_⟩
  rw [he, AddEquiv.apply_symm_apply, hc]

include he in
private theorem change_ker (r : E →+ C) (h : g.ker = r.range) :
    f.ker = (e.symm.toAddMonoidHom.comp r).range := by
  apply AddSubgroup.ext
  intro a
  rw [AddMonoidHom.mem_ker, ← e'.map_eq_zero_iff, he, ← AddMonoidHom.mem_ker, h]
  exact ⟨fun ⟨b, hb⟩ => ⟨b, e.symm_apply_eq.mpr hb⟩,
    fun ⟨b, hb⟩ => ⟨b, e.symm_apply_eq.mp hb⟩⟩

end Transfer

attribute [local instance] smallNisnevichGrothendieck
attribute [local instance] IsRegularLocalRing.isDomain punctured_noetherian punctured_regular_normal

open RingMilnor MilnorSupport

variable {R : Type u} [CommRing R] [IsRegularLocalRing R] [HenselianLocalRing R]
    (hdim : ringKrullDim R = 2) {I J : (Spec (.of R)).IdealSheafData}
    (hi : genericPoint (Spec (.of R)) ∉ I.support) (hj : genericPoint (Spec (.of R)) ∉ J.support)
    (i : I ≤ J) (n : ℕ)

local notation "Y" => puncturedSpectrum R
local notation "j" => puncturedSpectrumInclusion R
local notation "F" => symbolsFunctor (n + 1)
local notation "z" => closedPointOfLocal R
local notation "hd" => height_generic_punctured R hdim
local notation "L" I:max => henselianRelativePunctureEquiv (z)
  (Eq.symm (punctured_singleton_local R)) (Iso.refl _) (F) I 0
local notation "A" => henselianAbsolutePunctureEquiv (z)
  (Eq.symm (punctured_singleton_local R)) (Iso.refl _) (F) 0

include hdim hi hj in
theorem surfaceRelax_surjective :
    Function.Surjective (pointMap (relax (F) i) (z).val 2) := by
  let := punctured_regular_integral hdim
  exact change_surjective _ _ (L I) (L J)
    (henselianRelativePunctureEquiv_relax (z) (punctured_singleton_local R).symm
      (Iso.refl _) (F) i)
    (curveRelax_surjective (hd) (punctured_generic_notMem hi) (punctured_generic_notMem hj)
      (IdealSheafData.comap_mono (j) i) n)

include hdim hi in
theorem surfaceInclusion_surjective :
    Function.Surjective (pointMap (kernel.ι (reduce (F) I)) (z).val 2) := by
  let := punctured_regular_integral hdim
  exact change_surjective _ _ (L I) (A)
    (henselianRelativePunctureEquiv_inclusion (z) (punctured_singleton_local R).symm
      (Iso.refl _) (F))
    (curveInclusion_surjective (hd) (punctured_generic_notMem hi) n)

include hdim in
/-- The contributions from the new congruences at the old boundary primes. -/
def surfaceBoundaryClass (K : (Y).IdealSheafData) :
    let := punctured_regular_integral hdim
    BoundaryChangeTerms n (I.comap (j)) K →+ PointH (relative (F) I) (z).val 2 := by
  let := punctured_regular_integral hdim
  exact (L I).symm.toAddMonoidHom.comp
    (boundaryChangeClass (hd) (punctured_generic_notMem hi) n K)

include hj in
theorem surfaceRelax_ker :
    (pointMap (relax (F) i) (z).val 2).ker =
      (surfaceBoundaryClass hdim hi n (J.comap (j))).range := by
  let := punctured_regular_integral hdim
  exact change_ker _ _ (L I) (L J)
    (henselianRelativePunctureEquiv_relax (z) (punctured_singleton_local R).symm
      (Iso.refl _) (F) i) _
    (curveRelax_boundary_ker (hd) (punctured_generic_notMem hi) (punctured_generic_notMem hj)
      (IdealSheafData.comap_mono (j) i) n)

theorem surfaceInclusion_ker :
    (pointMap (kernel.ι (reduce (F) I)) (z).val 2).ker =
      (surfaceBoundaryClass hdim hi n ⊤).range := by
  let := punctured_regular_integral hdim
  exact change_ker _ _ (L I) (A)
    (henselianRelativePunctureEquiv_inclusion (z) (punctured_singleton_local R).symm
      (Iso.refl _) (F)) _
    (curveInclusion_boundary_ker (hd) (punctured_generic_notMem hi) n)

end AlgebraicGeometry.Scheme.Nisnevich
