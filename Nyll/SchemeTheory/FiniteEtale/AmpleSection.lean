/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Divisors.AmpleSection
public import Nyll.SchemeTheory.FiniteEtale.Basic
public import Nyll.SchemeTheory.LocalGeometry.SmoothDepthDimension

import StacksFrontier.AlgebraicGeometry.FundamentalGroup.LefschetzZeroSchemePurity
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.PurityBranchLocus.RegularPurity
import StacksFrontier.AlgebraicGeometry.PowerFamilyBridge.Ample

/-! # Lefschetz for a smooth proper integral scheme over a field -/

public section

universe u

open CategoryTheory TopologicalSpace Stacks.FundamentalGroup

namespace AlgebraicGeometry

open scoped Scheme.Modules

/-- Restriction to an ample divisor on a smooth proper integral scheme of
dimension at least three induces an equivalence on finite étale covers.
The divisor itself need not be smooth. -/
theorem FiniteEtale.isEquivalence_pullback_zeroScheme_of_smooth
    {k : Type u} [Field k] {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ Spec (.of k)) [Smooth p] [IsProper p]
    (L : X.Modules) [hinv : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (hL : Scheme.Modules.IsAmple X L) (hdim : (3 : WithBot ℕ∞) ≤ topologicalKrullDim X)
    (s : Γ(L, ⊤)) :
    (FiniteEtale.pullback (zeroScheme X L s).subschemeι).IsEquivalence := by
  let _ : Stacks.Ample.IsInvertibleModule X L := hinv
  have ha := (Stacks.PowerFamilyBridge.modulesIsAmple_iff_isAmple X L).mp hL
  have : (finiteEtaleBaseChange (zeroScheme X L s).subschemeι).IsEquivalence := by
    refine isEquivalence_finiteEtaleBaseChange_zeroScheme_of_hasPurity_of_depth
      k p L ha s (fun x _ ↦ two_lt_depth_stalk_add_dim_closure_of_smooth p hdim x) ?_
    intro x _ hx
    have := isRegularLocalRing_stalk_of_smooth_over_field p x
    have hd : (2 : WithBot ℕ∞) ≤ topologicalKrullDim X := le_trans (by norm_num) hdim
    exact hasPurity_of_isRegularLocalRing _ (two_le_ringKrullDim_stalk_of_isClosed p hd x hx)
  unfold FiniteEtale.pullback
  infer_instance

end AlgebraicGeometry
