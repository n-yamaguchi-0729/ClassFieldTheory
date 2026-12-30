/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceReciprocityJets
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfacePrincipalLocus
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceBoundary
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceStalk

import Nyll.SchemeTheory.Nisnevich.PunctureCohomology

/-! # Global reciprocity implies vanishing on a boundary unit

Take characters on the interior branches at every closed boundary point.
Suppose they have a common modulus and satisfy the global sum formula on
pairs of rational functions. If a function satisfies the modulus at every
nonclosed boundary point, the local evaluation of its symbol with a unit is
zero, even where the function itself has a pole. -/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory TopologicalSpace Order Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open RingMilnor RingMilnor.Surface

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The characters on all the interior branches at closed boundary points. -/
abbrev SurfaceCharacters (A : Type v) [AddCommGroup A] :=
  ∀ x : Boundary I, ∀ p : InteriorPrime (I.stalkIdeal x.val.val), Additive (Kappa p.val)ˣ →+ A

variable {A : Type v} [AddCommGroup A] (χ : SurfaceCharacters I A)

/-- The same surface ideal bounds all the branch characters. -/
def HasSurfaceModulus : Prop := ∀ x, HasBranchModulus (I.stalkIdeal x.val.val) (χ x)

variable [IsIntegral X]

local notation "F" => X.functionField

/-- A nonzero rational function in the fraction field of the local ring. -/
abbrev rationalUnitAt (x : X) :=
  Units.map (functionFieldEquivFractionRing x).toRingEquiv.toRingHom.toMonoidHom

theorem rationalUnitAt_mem (x : X) (J : Ideal (X.presheaf.stalk x)) {u : (F)ˣ}
    (hu : u ∈ DVR.principal (F) J) :
    rationalUnitAt x u ∈ DVR.principal (FractionRing (X.presheaf.stalk x)) J := by
  obtain ⟨a, ha, he⟩ := (DVR.mem_principal _ _ _).mp hu
  refine (DVR.mem_principal _ _ _).mpr ⟨a, ha, ?_⟩
  change _ = functionFieldEquivFractionRing x (u : F)
  rw [← he, AlgEquiv.commutes]

theorem stalkFunctionEquiv_fieldPair (x : X) (u v : (F)ˣ) :
    Puncture.stalkFunctionEquiv x (fieldPair u v) =
      fieldPair (rationalUnitAt x u) (rationalUnitAt x v) := by
  rw [Puncture.stalkFunctionEquiv, symbolsEquiv_apply, fieldPair_eq, fieldPair_eq, map_symbol]
  apply congrArg symbol
  funext i
  fin_cases i <;> rfl

variable [IsNoetherian X] [IsNormal X]

attribute [local instance] IsNormal.stalk_normal

/-- The local sum at a closed point of the boundary, evaluated on the global function field. -/
def surfaceCharacter (x : Boundary I) : K (F) 2 →+ A :=
  (localCharacter (I.stalkIdeal x.val.val) (χ x)).comp
    (Puncture.stalkFunctionEquiv x.val.val).toAddMonoidHom

theorem surfaceCharacter_fieldPair (x : Boundary I) (u v : (F)ˣ) :
    surfaceCharacter I χ x (fieldPair u v) =
      localCharacter (I.stalkIdeal x.val.val) (χ x)
        (fieldPair (rationalUnitAt x.val.val u) (rationalUnitAt x.val.val v)) :=
  congrArg (localCharacter (I.stalkIdeal x.val.val) (χ x))
    (stalkFunctionEquiv_fieldPair x.val.val u v)

variable (hχ : HasSurfaceModulus I χ)

include hχ in
theorem surfaceCharacter_principal (x : Boundary I) {u : (F)ˣ}
    (hu : u ∈ principalAt I x.val.val) (v : (F)ˣ) :
    surfaceCharacter I χ x (fieldPair u v) = 0 := by
  rw [surfaceCharacter_fieldPair]
  exact localCharacter_principal_left _ _ (hχ x) (rationalUnitAt_mem _ _ hu) _

include hχ in
theorem exists_surfaceCharacter_jet (x : Boundary I) (hd : coheight x.val.val = 2) (u : (F)ˣ) :
    ∃ n, ∀ v ∈ jetUnits x.val.val n, surfaceCharacter I χ x (fieldPair u v) = 0 := by
  obtain ⟨n, hn⟩ := exists_localCharacter_jet _ (Puncture.dim_two_iff.mpr hd) _ (hχ x)
    (rationalUnitAt x.val.val u)
  refine ⟨n, fun v hv => ?_⟩
  rw [surfaceCharacter_fieldPair]
  exact hn _ (rationalUnitAt_mem _ _ hv)

variable (hX : HasCommonAffine X) (hd : ∀ x : Boundary I, coheight x.val.val = 2)
    (hr : ∀ u v, ∑ᶠ x, surfaceCharacter I χ x (fieldPair u v) = 0)

include hχ hX hd hr in
theorem surfaceCharacter_regularUnits (x : Boundary I) {u v : (F)ˣ}
    (hu : GenericallyPrincipal I u) (hv : v ∈ regularUnits x.val.val) :
    surfaceCharacter I χ x (fieldPair u v) = 0 := by
  let g := fun x : Boundary I => x.val.val
  have hg : Function.Injective g := Subtype.val_injective.comp Subtype.val_injective
  have hs : {y : Boundary I | u ∉ principalAt I (g y)}.Finite := by
    exact ((hu.finite_exceptions I).preimage hg.injOn).subset
      (fun y hy => ⟨y.property, hy⟩)
  refine vanishing_on_regularUnits hX g hg (fun y => y.val.property)
    (surfaceCharacter I χ) u _ hs ?_ ?_ (hr u) x hv
  · exact fun y hy => surfaceCharacter_principal I χ hχ y (not_not.mp hy)
  · exact fun y => exists_surfaceCharacter_jet I χ hχ y (hd y) u

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
