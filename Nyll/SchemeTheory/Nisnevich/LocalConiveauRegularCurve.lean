/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauSectionRelations
public import Nyll.SchemeTheory.Nisnevich.LocalConiveauSectionFlag

/-! # Factorization of regular-curve classes through Milnor residue -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau

variable {X : Scheme.{u}} {x y z : X} {r n : ℕ} {U V W : X.Opens}

open Stacks.Chow IsRegularLocalRing

attribute [local instance] isIntegral_integralComponentAt
    Stacks.Chow.isLocallyNoetherian_integralComponentSubscheme

variable {s : ℕ}

local notation "R" => X.presheaf.stalk x

open RingMilnor RingMilnor.Surface DirectSum

attribute [local instance] smallNisnevichGrothendieck
attribute [local instance] IsRegularLocalRing.isDomain IsRegularLocalRing.uniqueFactorizationMonoid

variable [IsNoetherian X] {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}}
    (b : LowerSymbols F x r n)

open Puncture (Germ)

namespace LowerSymbols

open Section

variable {J : Ideal (X.presheaf.stalk x)} (hj : RegularSection J 2)

local notation "S" => (R) ⧸ J
local notation "j" => (PrimeSpectrum.mk J hj.isPrime : PrimeSpectrum (R))

variable [IsRegularLocalRing (X.presheaf.stalk x)] (hd : coheight x = ((r + 2 : ℕ) : ℕ∞))

private theorem exists_surface_through {A : Type u} [CommRing A] [IsLocalRing A]
    {I C : Ideal A} (h : RegularSection I (r + 2)) (hc : RegularSection C 1) (i : I ≤ C) :
    ∃ J : Ideal A, RegularSection J 2 ∧ J ≤ C := by
  induction r generalizing I with
  | zero => exact ⟨I, h, i⟩
  | succ r ih =>
    obtain ⟨a, ha, ha'⟩ := h.exists_curve_direction (by omega) hc
    exact ih (h.cut (hc.le_maximalIdeal ha) ha')
      (sup_le i (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha)))

/-- A surface section contributes through its local Gersten quotient. -/
def sectionClass :
    letI := hj.1
    Gersten.Classes (S) n →+ Germ F x (r + 1) := by
  have := hj.1
  exact QuotientAddGroup.lift _ (b.sectionMap hj hd) (by
    rintro _ ⟨a, rfl⟩
    exact b.sectionMap_residues hj hd a)

/-- The contribution from a chosen flag, already expressed on the
Milnor group of the closed residue field. -/
def flagCurve :
    letI := hj.1
    ParameterFlag (S) → (K (X.residueField x) n →+ Germ F x (r + 1)) := by
  have := hj.1
  intro f
  exact (b.sectionClass hj hd).comp ((Gersten.flagClass f n).comp
    (symbolsEquiv (primeClosedEquiv x (j)) n).symm.toAddMonoidHom)

theorem flagCurve_residue :
    letI := hj.1
    ∀ (f : ParameterFlag (S)) (a : K (X.residueField (branch hj hd f.branch).val) (n + 1)),
      b.flagCurve hj hd f
          (milnorResidue (immediate_of_coheight (branch hj hd f.branch).property.2 hd
            (branch hj hd f.branch).property.1) n a) =
        b.curveAt hd (branch hj hd f.branch) a := by
  have := hj.1
  intro f a
  let e := curveEquiv x (j) f.branch.val
  obtain ⟨u, rfl⟩ := (symbolsEquiv e (n + 1)).surjective a
  let ε := symbolsEquiv (primeClosedEquiv x (j)) n
  have he : ε.symm (milnorResidue (immediate_of_coheight (branch hj hd f.branch).property.2 hd
      (branch hj hd f.branch).property.1) n (symbolsEquiv e (n + 1) u)) =
      Gersten.regularBoundary f n u :=
    ε.symm_apply_eq.mpr (residue_flag hj hd f u)
  refine (congrArg (fun z => b.sectionClass hj hd (Gersten.flagClass f n z)) he).trans ?_
  exact (congrArg (b.sectionClass hj hd) (Gersten.flagClass_regularBoundary f n u)).trans
    (b.sectionMap_single hj hd f.branch u)

/-- The class of a local regular curve factors through its Milnor residue.
The factorization is obtained on a regular surface containing that curve. -/
theorem exists_curveMap {C : Ideal (X.presheaf.stalk x)} (hc : RegularSection C 1) :
    ∃ i : K (X.residueField x) n →+ Germ F x (r + 1),
      ∀ a : K (X.residueField (sectionPoint (s := 1) hd hc).val) (n + 1),
        i (milnorResidue (immediate_of_coheight (sectionPoint (s := 1) hd hc).property.2 hd
          (sectionPoint (s := 1) hd hc).property.1) n a) =
            b.curveAt hd (sectionPoint (s := 1) hd hc) a := by
  obtain ⟨I, hI, le⟩ := exists_surface_through (regularSection_bot (local_dimension hd)) hc bot_le
  have := hI.1
  obtain ⟨f, rfl⟩ := Gersten.exists_flagIdeal hI hc le
  exact ⟨b.flagCurve hI hd f, b.flagCurve_residue hI hd f⟩

end LowerSymbols

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
