/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.LocalConiveauSectionTerms

/-! # The local surface relations vanish in punctured cohomology

The surface Gersten differential is carried into the local coniveau
differential. This step uses compatibility on regular arrows only.
-/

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

/-- Apply the lower symbols simultaneously to each local curve. -/
def curveTerms : SymbolTerms x (r + 1) (n + 1) →+ Terms F x (r + 1) (r + 1) :=
  DFinsupp.mapRange.addMonoidHom b.curve

theorem curveTerms_apply (a : SymbolTerms x (r + 1) (n + 1)) (y : Stratum x (r + 1)) :
    b.curveTerms a y = b.curve y (a y) := rfl

open Classical in
theorem curveTerms_of (y : Stratum x (r + 1)) (a : K (X.residueField y.val) (n + 1)) :
    b.curveTerms
      (DirectSum.of (fun z : Stratum x (r + 1) => K (X.residueField z.val) (n + 1)) y a) =
      b.curveTerm y a :=
  DFinsupp.mapRange_single (f := fun w => b.curve w) (hf := fun w => map_zero (b.curve w))

variable [IsRegularLocalRing (X.presheaf.stalk x)] (hd : coheight x = ((r + 2 : ℕ) : ℕ∞))

theorem curveTerms_singleTerm (p : HeightOnePrime (X.presheaf.stalk x ⧸ J))
    (a : K (Kappa p) (n + 1)) :
    b.curveTerms (singleTerm hj hd p n a) =
      b.curveTerm (branch hj hd p) (RingMilnor.map (curveEquiv x (j) p.val).toRingHom (n + 1) a) :=
  b.curveTerms_of (branch hj hd p)
    (RingMilnor.map (curveEquiv x (j) p.val).toRingHom (n + 1) a)

local notation "z₀" => sectionPoint hd hj
local notation "ε" => primeFieldEquiv x (j) (FractionRing (S))

open Classical in
theorem curveTerms_residues (a : K (FractionRing (X.presheaf.stalk x ⧸ J)) (n + 2)) :
    letI := hj.1
    b.curveTerms (includeTerms hj hd n (Gersten.residues (S) n a)) =
      termBoundary F x r r (DirectSum.of (fun z : Stratum x r => PointH F z.val r)
        (z₀) (b.surface (z₀) (RingMilnor.map (ε).toRingHom (n + 2) a))) := by
  have := hj.1
  apply DFinsupp.ext
  intro y
  rw [curveTerms_apply]
  by_cases h : (z₀).val ⤳ y.val
  · obtain ⟨p, rfl⟩ := (mem_range_branch hj hd y).mpr h
    have := RingMilnor.Surface.dvr p
    have hv := closure_regular x (j) p.val
      (immediate_of_coheight (z₀).property.2 (branch hj hd p).property.2 h)
    rw [termBoundary_of_specializes _ _ h, includeTerms_branch]
    refine Eq.trans ?_ (b.compatible _ _ h hv
      (RingMilnor.map (ε).toRingHom (n + 2) a)).symm
    exact congrArg (b.curve (branch hj hd p))
      (residue_on_section x (j) p.val
        (immediate_of_coheight (z₀).property.2 (branch hj hd p).property.2 h) a).symm
  rw [termBoundary_of_not_specializes _ _ h, includeTerms_outside hj hd y h, map_zero]

/-- Contribution of a regular surface section to punctured cohomology. -/
def sectionMap : Gersten.Residues (S) n →+ Germ F x (r + 1) :=
  (termsToGerm hd F (r + 1)).comp (b.curveTerms.comp (includeTerms hj hd n))

theorem sectionMap_single (p : HeightOnePrime (X.presheaf.stalk x ⧸ J))
    (a : K (Kappa p) (n + 1)) :
    b.sectionMap hj hd (Gersten.single p n a) =
      b.curveAt hd (branch hj hd p)
        (RingMilnor.map (curveEquiv x (j) p.val).toRingHom (n + 1) a) := by
  rw [sectionMap, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, includeTerms_single,
    b.curveTerms_singleTerm]
  rfl

theorem sectionMap_residues (a : K (FractionRing (X.presheaf.stalk x ⧸ J)) (n + 2)) :
    letI := hj.1
    b.sectionMap hj hd (Gersten.residues (S) n a) = 0 := by
  have := hj.1
  rw [sectionMap, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, b.curveTerms_residues,
    termsToGerm_termBoundary]

end LowerSymbols

end AlgebraicGeometry.Scheme.Nisnevich.LocalConiveau
