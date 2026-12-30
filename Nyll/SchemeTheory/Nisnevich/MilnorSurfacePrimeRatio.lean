/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceDenominator
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceShiftVanishing
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceEtaleSymbol

/-! # Representing a generic congruence by a ratio at a prime germ

The two terms of the ratio may be taken regular and invertible along
every generic point of the modulus and along one additional branch
where the rational function is a unit. -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace Order Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor RingMilnor.Surface

variable {X : Scheme.{u}} (I : X.IdealSheafData) (x : X)

local notation "F" => X.functionField
local notation "R" => X.presheaf.stalk x
local notation "ι" => algebraMap (R) (F)

theorem germ_notMem_prime (p : HeightOnePrime (R)) {U : X.Opens} (hx : x ∈ U)
    {a : Γ(X, U)} (h : pointOfHeightOnePrime p ∈ X.basicOpen a) :
    X.presheaf.germ U x hx a ∉ p.val.asIdeal := by
  rw [← Puncture.isUnit_specializes_iff,
    X.presheaf.germ_stalkSpecializes_apply hx (pointOfHeightOnePrime_specializes p)]
  exact (X.mem_basicOpen _ _ _).mp h

variable [IsIntegral X]

theorem exists_stalk_ratio (hX : HasCommonAffine X) (hf : (boundaryGenerics I).Finite)
    (p : HeightOnePrime (R)) {u : X.functionFieldˣ} (hu : GenericallyPrincipal I u)
    (hp : u ∈ principalAt I (pointOfHeightOnePrime p)) :
    ∃ (a₀ n : R) (a : X.functionFieldˣ), GenericallyRegular I a ∧
      (a : F) = ι a₀ ∧ (u : F) * a = ι (a₀ + n) ∧ n ∈ I.stalkIdeal x ∧
      a₀ * (a₀ + n) ∉ p.val.asIdeal := by
  let q := pointOfHeightOnePrime p
  let s := insert q (boundaryGenerics I)
  have hs : s.Finite := hf.insert _
  obtain ⟨U, hU, hmem⟩ := hX _ (hs.insert x)
  have hx := hmem (Set.mem_insert x _)
  let : Nonempty U := ⟨⟨_, hx⟩⟩
  have hsU : s ⊆ U := (Set.subset_insert _ _).trans hmem
  have h (y : X) (hy : y ∈ s) : u ∈ principalAt I y :=
    hy.elim (fun e => e.symm ▸ hp) (fun h => hu _ h.1 h.2)
  obtain ⟨A, D, hI, e, hA, hD⟩ :=
    exists_common_ratio hU s hs hsU I u (Set.insert_nonempty _ _) h
  let f := X.presheaf.germ U x hx
  have hd : f D ∉ p.val.asIdeal := germ_notMem_prime x p hx (hD (Set.mem_insert _ _))
  have ha : f A ∉ p.val.asIdeal := germ_notMem_prime x p hx (hA (Set.mem_insert _ _))
  have hd' : f D ≠ 0 := fun he => hd (he ▸ Ideal.zero_mem _)
  let a := Puncture.genericUnit x hd'
  have ea : (a : F) = X.germToFunctionField U D :=
    X.algebraMap_germ_eq_germToFunctionField hx D
  refine ⟨f D, f (A - D), a, ?_, rfl, ?_, I.germ_mem_stalkIdeal ⟨U, hU⟩ hx hI, ?_⟩
  · intro η hη hn
    exact regularUnits_of_section ea (hD (Set.mem_insert_of_mem _ ⟨hη, hn⟩))
  · rw [ea, e, map_sub, add_sub_cancel]
    exact (X.algebraMap_germ_eq_germToFunctionField hx A).symm
  · rw [map_sub, add_sub_cancel]
    exact (p.val.asIdeal.primeCompl.mul_mem hd ha)

variable [IsNoetherian X] [IsNormal X] [JacobsonSpace X]
    {A : Type v} [AddCommGroup A] (χ : SurfaceCharacters I A)
    (hχ : HasSurfaceModulus I χ) (hX : HasCommonAffine X)
    (hd : ∀ x : Boundary I, coheight x.val.val = 2)
    (hr : ∀ u v, ∑ᶠ x, surfaceCharacter I χ x (fieldPair u v) = 0)
    (hf : (boundaryGenerics I).Finite)

include hχ hX hd hr hf in
theorem surfaceCharacter_prime_regular (z : Boundary I) {u b : X.functionFieldˣ}
    (hu : GenericallyPrincipal I u) (hb : GenericallyRegular I b)
    {b₀ : X.presheaf.stalk z.val.val} (hp : Prime b₀)
    (eb : (b : F) = algebraMap _ (F) b₀)
    (hq : u ∈ principalAt I (pointOfHeightOnePrime (primeDivisor hp))) :
    surfaceCharacter I χ z (fieldPair u b) = 0 := by
  obtain ⟨a₀, n, a, ha, ea, eu, hn, h⟩ := exists_stalk_ratio I _ hX hf _ hu hq
  rw [primeDivisor_asIdeal, Ideal.mem_span_singleton] at h
  exact surfaceCharacter_prime_ratio I χ hχ hX hd hr hf z hu ha hb ea eb eu hn hp h

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
