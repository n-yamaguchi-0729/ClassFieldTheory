/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauLowerComplete
public import Nyll.SchemeTheory.Nisnevich.LocalConiveauSectionRange
public import Nyll.SchemeTheory.Nisnevich.LocalConiveauSectionBoundary
public import Nyll.SchemeTheory.Nisnevich.LocalConiveauSectionResidue

/-! # Embedding the local Gersten terms of a regular section -/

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

namespace Section

variable {J : Ideal (X.presheaf.stalk x)} (hj : RegularSection J 2)

local notation "S" => (R) ⧸ J
local notation "j" => (PrimeSpectrum.mk J hj.isPrime : PrimeSpectrum (R))

variable [IsRegularLocalRing (X.presheaf.stalk x)] (hd : coheight x = ((r + 2 : ℕ) : ℕ∞))

open Classical in
/-- Include one branch using its residue-field coordinates. -/
def singleTerm (p : HeightOnePrime (X.presheaf.stalk x ⧸ J)) (n : ℕ) :
    K (Kappa p) (n + 1) →+ SymbolTerms x (r + 1) (n + 1) :=
  (DirectSum.of (fun y : Stratum x (r + 1) => K (X.residueField y.val) (n + 1))
    (branch hj hd p)).comp (RingMilnor.map (curveEquiv x (j) p.val).toRingHom (n + 1))

open Classical in
/-- Include the direct sum on the surface into the sum on the local scheme. -/
def includeTerms (n : ℕ) :
    Gersten.Residues (S) n →+ SymbolTerms x (r + 1) (n + 1) :=
  DFinsupp.sumAddHom fun p => singleTerm hj hd p n

theorem includeTerms_single (p : HeightOnePrime (X.presheaf.stalk x ⧸ J))
    (a : K (Kappa p) (n + 1)) :
    includeTerms hj hd n (Gersten.single p n a) = singleTerm hj hd p n a := by
  classical
  exact DFinsupp.sumAddHom_single (fun q => singleTerm hj hd q n) p a

theorem includeTerms_branch (p : HeightOnePrime (X.presheaf.stalk x ⧸ J))
    (a : Gersten.Residues (S) n) :
    includeTerms hj hd n a (branch hj hd p) =
      RingMilnor.map (curveEquiv x (j) p.val).toRingHom (n + 1) (a p) := by
  classical
  induction a using DirectSum.induction_on with
  | zero =>
    rw [map_zero, DirectSum.zero_apply, DirectSum.zero_apply, map_zero]
    rfl
  | add a b ha hb =>
    rw [map_add, DirectSum.add_apply, ha, hb, DirectSum.add_apply, map_add]
    rfl
  | of q b =>
    change includeTerms hj hd n (Gersten.single q n b) _ = _
    erw [includeTerms_single, singleTerm, AddMonoidHom.comp_apply]
    by_cases h : q = p
    · subst q
      erw [DirectSum.of_eq_same, DirectSum.of_eq_same]
      rfl
    erw [DirectSum.of_eq_of_ne _ _ _ (fun e => h (branch_injective hj hd e.symm)),
      DirectSum.of_eq_of_ne _ _ _ (Ne.symm h), map_zero]
    rfl

theorem includeTerms_outside (y : Stratum x (r + 1))
    (h : ¬ (sectionPoint hd hj).val ⤳ y.val) (a : Gersten.Residues (S) n) :
    includeTerms hj hd n a y = 0 := by
  classical
  induction a using DirectSum.induction_on with
  | zero => rw [map_zero, DirectSum.zero_apply]
  | add a b ha hb => rw [map_add, DirectSum.add_apply, ha, hb, zero_add]
  | of q b =>
    change includeTerms hj hd n (Gersten.single q n b) _ = _
    erw [includeTerms_single, singleTerm, AddMonoidHom.comp_apply]
    exact DirectSum.of_eq_of_ne _ _ _ fun he =>
      h ((mem_range_branch hj hd y).mp ⟨q, he.symm⟩)

end Section

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
