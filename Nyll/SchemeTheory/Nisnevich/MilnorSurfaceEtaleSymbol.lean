/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceStalk
public import Nyll.SchemeTheory.Nisnevich.MilnorSurfaceEtaleFlag

/-! # The rational symbol of a parameter flag

The flag gives the generic symbol of the two parameters. Its residue
along the first parameter is precisely the generator of the flag.
Both the symbol and its expression via sections are compatible with
pullback to étale neighbourhoods. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory TopologicalSpace IsLocalRing Stacks.Chow

namespace AlgebraicGeometry.Scheme.Nisnevich.Puncture

open RingMilnor RingMilnor.Surface MilnorSupport

variable {X : Scheme.{u}} (x : X)

theorem isUnit_specializes_iff (p : HeightOnePrime (X.presheaf.stalk x))
    (z : X.presheaf.stalk x) :
    IsUnit (X.presheaf.stalkSpecializes (pointOfHeightOnePrime_specializes p) z) ↔
      z ∉ p.val.asIdeal := by
  let h := pointOfHeightOnePrime_specializes p
  let : Algebra (X.presheaf.stalk x) (X.presheaf.stalk (pointOfHeightOnePrime p)) :=
    (X.presheaf.stalkSpecializes h).hom.toAlgebra
  let : IsLocalization p.val.asIdeal.primeCompl (X.presheaf.stalk (pointOfHeightOnePrime p)) :=
    isLocalization_stalk_of_specializes h p.val rfl
  exact IsLocalization.AtPrime.isUnit_to_map_iff _ p.val.asIdeal z

variable [IsIntegral X]

/-- A nonzero germ viewed as a rational function. -/
def genericUnit {z : X.presheaf.stalk x} (hz : z ≠ 0) : X.functionFieldˣ :=
  Units.mk0 (algebraMap (X.presheaf.stalk x) X.functionField z)
    (fun he => hz (IsFractionRing.injective _ _ (he.trans (map_zero _).symm)))

@[simp]
theorem genericUnit_val {z : X.presheaf.stalk x} (hz : z ≠ 0) :
    (genericUnit x hz : X.functionField) =
      algebraMap (X.presheaf.stalk x) X.functionField z := rfl

theorem genericUnit_fraction {z : X.presheaf.stalk x} (hz : z ≠ 0) :
    Units.map (functionFieldEquivFractionRing x).toRingEquiv.toRingHom.toMonoidHom
      (genericUnit x hz) = fractionUnit hz :=
  Units.ext ((functionFieldEquivFractionRing x).commutes z)

variable [IsLocallyNoetherian X] (a : ParameterFlag (X.presheaf.stalk x))

theorem not_isUnit_specializes_t_iff (q : Branch x) :
    ¬ IsUnit (X.presheaf.stalkSpecializes q.property.1 a.t) ↔
      q.val = pointOfHeightOnePrime a.branch := by
  obtain ⟨p, rfl⟩ := (heightOnePrimeEquivCoheightOneGenerization x).surjective q
  change ¬ IsUnit (X.presheaf.stalkSpecializes (pointOfHeightOnePrime_specializes p) a.t) ↔
    pointOfHeightOnePrime p = pointOfHeightOnePrime a.branch
  rw [isUnit_specializes_iff, not_not, ← primeDivisor_eq_iff a.ht,
    pointOfHeightOnePrime_injective.eq_iff]
  exact eq_comm

theorem isUnit_specializes_s :
    IsUnit (X.presheaf.stalkSpecializes (pointOfHeightOnePrime_specializes a.branch) a.s) :=
  (isUnit_specializes_iff x a.branch a.s).mpr a.s_notMem

theorem flag_s_ne_zero : a.s ≠ 0 := fun h => a.s_notMem (h.symm ▸ Ideal.zero_mem _)

/-- Rational symbol in the order first parameter, second parameter. -/
def flagSymbol : K X.functionField 2 :=
  symbol ![genericUnit x a.ht.ne_zero, genericUnit x (flag_s_ne_zero x a)]

theorem stalkFunctionEquiv_flagSymbol :
    stalkFunctionEquiv x (flagSymbol x a) = pair a.ht.ne_zero (flag_s_ne_zero x a) := by
  rw [stalkFunctionEquiv, symbolsEquiv_apply, flagSymbol, map_symbol, pair]
  apply congrArg symbol
  funext i
  fin_cases i
  · exact genericUnit_fraction x a.ht.ne_zero
  · exact genericUnit_fraction x (flag_s_ne_zero x a)

attribute [local instance] IsNormal.stalk_normal

theorem stalkBranchEquiv_flagSymbol [IsNormal X] :
    let : IsDiscreteValuationRing (X.presheaf.stalk (pointOfHeightOnePrime a.branch)) :=
      Branch.dvr (heightOnePrimeEquivCoheightOneGenerization x a.branch)
    stalkBranchEquiv x a.branch
      (stalkResidue (pointOfHeightOnePrime a.branch) 1 (flagSymbol x a)) =
        a.generator a.branch := by
  intro hv
  rw [stalkBranchEquiv_stalkResidue, stalkFunctionEquiv_flagSymbol,
    ParameterFlag.generator, component, single_apply]
  exact residueAt_pair_of_prime a.ht (flag_s_ne_zero x a) a.s_notMem

/-- A single residue on the flag divisor represents the algebraic generator. -/
theorem stalkDivisorEquiv_flagSymbol [IsNormal X] [DecidableEq (Branch x)] :
    let : IsDiscreteValuationRing (X.presheaf.stalk (pointOfHeightOnePrime a.branch)) :=
      Branch.dvr (heightOnePrimeEquivCoheightOneGenerization x a.branch)
    stalkDivisorEquiv x (DirectSum.of (fun z : Branch x => K (X.residueField z.val) 1)
      (heightOnePrimeEquivCoheightOneGenerization x a.branch)
      (stalkResidue (pointOfHeightOnePrime a.branch) 1 (flagSymbol x a))) = a.generator := by
  intro hv
  apply DFinsupp.ext
  intro p
  rw [stalkDivisorEquiv_apply]
  by_cases h : a.branch = p
  · subst p
    erw [DirectSum.of_eq_same]
    exact stalkBranchEquiv_flagSymbol x a
  · erw [DirectSum.of_eq_of_ne _ _ _ ((heightOnePrimeEquivCoheightOneGenerization x).injective.ne
      (Ne.symm h)), map_zero, ParameterFlag.generator, component, single_apply_ne h]

omit [IsLocallyNoetherian X] in
theorem genericUnit_of_section {U V : X.Opens} (h : x ∈ U) (i : V ≤ U) [Nonempty V]
    {z : X.presheaf.stalk x} (hz : z ≠ 0) (t : Γ(X, U)) (ht : X.presheaf.germ U x h t = z)
    (b : Γ(X, V)ˣ) (hb : (b : Γ(X, V)) = X.presheaf.map (homOfLE i).op t) :
    Units.map (algebraMap Γ(X, V) X.functionField).toMonoidHom b = genericUnit x hz := by
  let : Nonempty U := ⟨⟨x, h⟩⟩
  apply Units.ext
  change X.germToFunctionField V (b : Γ(X, V)) =
    algebraMap (X.presheaf.stalk x) X.functionField z
  rw [hb, ← ht, X.algebraMap_germ_eq_germToFunctionField h t]
  exact X.presheaf.germ_res_apply (homOfLE i) (genericPoint X)
    ((genericPoint_specializes _).mem_open V.isOpen (Classical.choice ‹Nonempty V›).property) t

/-- On a nonempty smaller open where both representatives are invertible,
the symbol of the two sections represents the flag symbol. -/
theorem flagSymbol_of_sections {U V : X.Opens} (h : x ∈ U) (i : V ≤ U) [Nonempty V]
    (t s : Γ(X, U)) (ht : X.presheaf.germ U x h t = a.t)
    (hs : X.presheaf.germ U x h s = a.s) (b : Fin 2 → Γ(X, V)ˣ)
    (htb : (b 0 : Γ(X, V)) = X.presheaf.map (homOfLE i).op t)
    (hsb : (b 1 : Γ(X, V)) = X.presheaf.map (homOfLE i).op s) :
    RingMilnor.map (algebraMap Γ(X, V) X.functionField) 2 (symbol b) = flagSymbol x a := by
  rw [map_symbol, flagSymbol]
  apply congrArg symbol
  funext k
  fin_cases k
  · exact genericUnit_of_section x h i a.ht.ne_zero t ht (b 0) htb
  · exact genericUnit_of_section x h i (flag_s_ne_zero x a) s hs (b 1) hsb

/-- Étale pullback of the rational symbol is the symbol of the pulled-back flag. -/
theorem flagSymbol_pullback {Y : Scheme.{u}} [IsIntegral Y] [IsLocallyNoetherian Y]
    (f : Y ⟶ X) [Etale f] (y : Y)
    (hd : ringKrullDim (X.presheaf.stalk (f y)) = 2)
    (b : ParameterFlag (X.presheaf.stalk (f y))) :
    RingMilnor.map (f.denseFieldMap (denseRange_of_etale f)) 2 (flagSymbol (f y) b) =
      flagSymbol y (pullFlag f y hd b) := by
  rw [flagSymbol, flagSymbol, map_symbol]
  apply congrArg symbol
  funext i
  apply Units.ext
  fin_cases i
  · exact f.functionFieldMap_algebraMap_stalk _ y b.t
  · exact f.functionFieldMap_algebraMap_stalk _ y b.s

end AlgebraicGeometry.Scheme.Nisnevich.Puncture
