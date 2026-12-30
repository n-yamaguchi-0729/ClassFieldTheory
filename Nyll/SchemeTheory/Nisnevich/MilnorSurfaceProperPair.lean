/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceProperRatio

/-! # Disjoint principal divisors in the local field of fractions

If the two divisors have no common component through the point,
one can clear the denominator of the second function without creating
a common component. Principal units at the closed point first enforce
the required conditions at the distant boundary components.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace Order Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor RingMilnor.Surface

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormal X] [JacobsonSpace X]
    (I : X.IdealSheafData) {A : Type v} [AddCommGroup A] (χ : SurfaceCharacters I A)
    (hχ : HasSurfaceModulus I χ) (hX : HasCommonAffine X)
    (hd : ∀ x : Boundary I, coheight x.val.val = 2)
    (hr : ∀ u v, ∑ᶠ x, surfaceCharacter I χ x (fieldPair u v) = 0)
    (hi : genericPoint X ∉ I.support) (hf : (boundaryGenerics I).Finite) (x : Boundary I)

local notation "R" => X.presheaf.stalk x.val.val
local notation "E" => FractionRing (R)
local notation "J" => I.stalkIdeal x.val.val

attribute [local instance] IsNormal.stalk_normal

include hχ hX hd hr hf in
theorem surfaceCharacter_proper_pair {u b : X.functionFieldˣ}
    (hu : GenericallyPrincipal I u) (hb : GenericallyRegular I b)
    (T : Set (HeightOnePrime (R))) (hT : T.Finite)
    (hut : ∀ p ∉ T, u ∈ regularUnits (pointOfHeightOnePrime p))
    (hbt : ∀ p ∈ T, b ∈ regularUnits (pointOfHeightOnePrime p)) :
    surfaceCharacter I χ x (fieldPair u b) = 0 := by
  let s := (pointOfHeightOnePrime '' T) ∪ boundaryGenerics I
  have hs : s.Finite := (hT.image _).union hf
  obtain ⟨U, hU, hmem⟩ := hX _ (hs.insert x.val.val)
  have hx := hmem (Set.mem_insert x.val.val _)
  let : Nonempty U := ⟨⟨_, hx⟩⟩
  have hsU : s ⊆ U := (Set.subset_insert _ _).trans hmem
  have h (y : X) (hy : y ∈ s) : b ∈ regularUnits y := by
    rcases hy with ⟨q, hq, rfl⟩ | hq
    · exact hbt q hq
    · exact hb _ hq.1 hq.2
  obtain ⟨a, d, ha, hd', e, ha', hd''⟩ := exists_affine_regular_ratio hU s hs hsU h
  have hzero (c : Γ(X, U)) (hc : X.germToFunctionField U c ≠ 0) (hc' : s ⊆ X.basicOpen c) :
      surfaceCharacter I χ x (fieldPair u (Units.mk0 _ hc)) = 0 := by
    refine surfaceCharacter_proper_germ I χ hχ hX hd hr hf x hu
      (fun η hη hn => regularUnits_of_section rfl (hc' (Or.inr ⟨hη, hn⟩)))
      (X.algebraMap_germ_eq_germToFunctionField hx c).symm ?_
    intro p hp
    exact hut p (fun h => germ_notMem_prime _ p hx (hc' (Or.inl ⟨p, h, rfl⟩)) hp)
  have eb : b = Units.mk0 _ ha / Units.mk0 _ hd' := by
    apply Units.ext
    rw [Units.val_div_eq_div_val]
    exact (eq_div_iff hd').mpr e
  rw [eb, fieldPair_div_right, map_sub, hzero a ha ha', hzero d hd' hd'', sub_zero]

omit [IsNoetherian X] [JacobsonSpace X] in
private theorem unit_of_nonUnitPrimes_compl {p : HeightOnePrime (R)} {u : (E)ˣ}
    (hu : p ∉ nonUnitPrimes u) {l : X.functionFieldˣ} (hl : l ∈ principalAt I x.val.val) :
    ofRationalUnitAt x.val.val u * l ∈ regularUnits (pointOfHeightOnePrime p) := by
  obtain ⟨a, ha⟩ := not_not.mp hu
  have h : u ∈ DVR.principal (E) (⊤ : Ideal (At p)) :=
    (DVR.mem_principal _ _ _).mpr ⟨a, Submodule.mem_top, congrArg Units.val ha⟩
  have h' := ofRationalUnitAt_principal x.val.val p _ h
  rw [Ideal.map_top] at h'
  exact Subgroup.mul_mem _ h' (DVR.principal_mono _ le_top
    ((pointOfHeightOnePrime_specializes p).mem_open (isOpen_principalAt I l) hl))

include hχ hX hd hr hi hf in
theorem localCharacter_proper_pair {u b : (E)ˣ}
    (hu : ∀ p : boundaryPrimes (J),
      u ∈ DVR.principal (E) ((J).map (algebraMap (R) (At p.val))))
    (hb : ∀ p : boundaryPrimes (J), b ∈ DVR.principal (E) (⊤ : Ideal (At p.val)))
    (he : ∀ p ∈ nonUnitPrimes u, p ∉ nonUnitPrimes b) :
    localCharacter (J) (χ x) (fieldPair u b) = 0 := by
  obtain ⟨l, hl, hu'⟩ := exists_genericallyPrincipal I hd hi hX hf x
    (incidentPrincipal_of_fraction I x.val.val hd hi hu)
  obtain ⟨k, hk, hb'⟩ := exists_genericallyRegular I hd hi hX hf x
    (incidentRegular_of_fraction I x.val.val hd hi hb)
  have h := surfaceCharacter_proper_pair I χ hχ hX hd hr hf x hu' hb' _
    (nonUnitPrimes_finite u) (fun _ h => unit_of_nonUnitPrimes_compl I x h hl)
    (fun p h => unit_of_nonUnitPrimes_compl I x (he p h) hk)
  rw [fieldPair_mul_right, map_add, fieldPair_swap _ k, map_neg,
    surfaceCharacter_principal I χ hχ x hk, neg_zero, add_zero, fieldPair_mul_left, map_add,
    surfaceCharacter_principal I χ hχ x hl, add_zero, surfaceCharacter_fieldPair,
    rationalUnitAt_ofRationalUnitAt, rationalUnitAt_ofRationalUnitAt] at h
  exact h

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
