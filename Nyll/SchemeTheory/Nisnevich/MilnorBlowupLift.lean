/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupCenter
public import Nyll.SchemeTheory.Nisnevich.MilnorBlowupIndex

/-! # Lifting a valuation to the affine chart of its tangent direction -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow Polynomial

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

open MonicIrreducibleOfDegree

variable {V : Type u} [CommRing V] [IsLocalRing V]
    [IsLocalRing R] (u : R →+* V) [IsLocalHom u] (a : ParameterFlag R)

local notation "k" => ResidueField R

/-- A local lift of a specialization through a local chart. -/
def HasLift (S : Type u) [CommRing S] [IsLocalRing S] [Algebra R S] : Prop :=
  ∃ j : S →+* V, IsLocalHom j ∧ ∀ r, j (algebraMap R S r) = u r

theorem hasLift_of_ratio (x : V) (h : u a.t * x = u a.s) (p : Ideal (Polynomial k))
    [p.IsPrime] (hp : p = (eval₂RingHom (ResidueField.map u) (residue V x)).ker) :
    HasLift u (Spot a p) := by
  let j : Chart a →+* V := AdjoinRoot.lift u x (by
    rw [relation, eval₂_sub, eval₂_mul, eval₂_C, eval₂_X, eval₂_C, h, sub_self])
  have hj (r : R) : j (algebraMap R (Chart a) r) = u r := AdjoinRoot.lift_of _
  let e := eval₂RingHom (ResidueField.map u) (residue V x)
  have he : e.comp (fiberMap a) = (residue V).comp j := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun r => ?_) ?_
    · change e (fiberMap a (algebraMap R (Chart a) r)) =
        residue V (j (algebraMap R (Chart a) r))
      rw [fiberMap_algebraMap, hj]
      exact eval₂_C (ResidueField.map u) (residue V x) (a := residue R r)
    · change e (fiberMap a (ratio a)) = residue V (j (ratio a))
      rw [fiberMap_ratio, show j (ratio a) = x from AdjoinRoot.lift_root _]
      exact eval₂_X _ _
  have hk : above a p = (maximalIdeal V).comap j := by
    refine Ideal.ext fun b => ?_
    change fiberMap a b ∈ p ↔ j b ∈ maximalIdeal V
    rw [hp, RingHom.mem_ker, ← residue_eq_zero_iff]
    exact eq_iff_eq_cancel_right.mpr (DFunLike.congr_fun he b)
  obtain ⟨f, hf, hcf⟩ := exists_localization_map j (above a p) hk
  refine ⟨f, hf, fun r => ?_⟩
  rw [IsScalarTower.algebraMap_apply R (Chart a) (Spot a p), hcf, hj]

variable (hd : ringKrullDim R = 2)

theorem hasLift_affine (hu : (ResidueField.map u).Finite) (h : u a.t ∣ u a.s) :
    ∃ q : Affines k, HasLift u (Site a hd (some q)) := by
  obtain ⟨x, hx⟩ := h
  let := (ResidueField.map u).toAlgebra
  have : Module.Finite k (ResidueField V) := hu
  let b := residue V x
  let g := minpoly k b
  have hb : _root_.IsIntegral k b := Algebra.IsIntegral.isIntegral _
  let q : Affines k :=
    ⟨g.natDegree, ⟨g, minpoly.monic hb, minpoly.irreducible hb, rfl⟩⟩
  refine ⟨q, hasLift_of_ratio u a x hx.symm (pointIdeal (some q)) ?_⟩
  refine (pointIdeal_maximal _).eq_of_le (RingHom.ker_ne_top _) ?_
  exact (Ideal.span_singleton_le_iff_mem _).mpr (minpoly.aeval k b)

theorem hasLift_infinity (x : V) (hx : u a.t = u a.s * x)
    (hn : x ∈ maximalIdeal V) : HasLift u (Site a hd none) := by
  refine hasLift_of_ratio u (reverse a hd) x hx.symm (pointIdeal none) ?_
  refine (pointIdeal_maximal _).eq_of_le (RingHom.ker_ne_top _) ?_
  refine (Ideal.span_singleton_le_iff_mem _).mpr ?_
  change eval₂ (ResidueField.map u) (residue V x) X = 0
  rw [eval₂_X, (residue_eq_zero_iff _).mpr hn]

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup
