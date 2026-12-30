/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.FiniteEtale.AmpleSection
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.FiniteEtaleProperFiniteCase

/-! # Restricting finite étale covers to pullbacks of ample sections -/

public section

universe u

open CategoryTheory TopologicalSpace

namespace AlgebraicGeometry.FiniteEtale

section

attribute [local instance] finiteEtaleOverCategory finiteEtaleHasPullbacksAlong
  finiteEtaleIsStableUnderBaseChangeAlong

/-- Equivalences on the categories of finite étale covers compose. -/
theorem isEquivalence_pullback_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [(pullback f).IsEquivalence] [(pullback g).IsEquivalence] :
    (pullback (f ≫ g)).IsEquivalence := by
  let e : pullback (f ≫ g) ≅ pullback g ⋙ pullback f :=
    MorphismProperty.Over.pullbackComp (P := @IsFiniteEtale) (Q := ⊤) f g (f ≫ g) rfl
  exact Functor.isEquivalence_of_iso e.symm

end

/-- Pullback by an isomorphism is an equivalence on finite étale covers. -/
theorem isEquivalence_pullback_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (pullback f).IsEquivalence := by
  have := isEquivalence_finiteEtaleBaseChange_of_isIso f
  unfold pullback
  infer_instance

open scoped Scheme.Modules

/-- On a smooth proper integral scheme of dimension at least three, the
inverse image of an ample section by an affine morphism is a Lefschetz
section. The two ambient schemes may be over different fields. -/
theorem isEquivalence_pullback_zeroScheme_of_isPullback
    {k : Type u} [Field k] {X Y Z : Scheme.{u}} [IsIntegral Y]
    (p : Y ⟶ Spec (.of k)) [Smooth p] [IsProper p] (hd : 3 ≤ topologicalKrullDim Y)
    (L : X.Modules) [hinv : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L]
    (hL : Scheme.Modules.IsAmple X L) (s : Γ(L, ⊤))
    {g : Y ⟶ X} [IsAffineHom g] {i : Z ⟶ Y} {a : Z ⟶ (zeroScheme X L s).subscheme}
    (h : IsPullback i a g (zeroScheme X L s).subschemeι) :
    (pullback i).IsEquivalence := by
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace p
  let M := (Scheme.Modules.pullback g).obj L
  have : SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M :=
    @Stacks.Divisors.pullback_isInvertible _ _ g L hinv
  have hM : Scheme.Modules.IsAmple Y M := Scheme.Modules.isAmple_pullback_of_isAffineHom g L hL
  let D := zeroScheme X L s
  have : (pullback (D.comap g).subschemeι).IsEquivalence := by
    have he : zeroScheme Y M (pullbackGlobalSections g L s) = D.comap g :=
      Stacks.Divisors.zeroScheme_pullback g L s
    rw [← he]
    exact isEquivalence_pullback_zeroScheme_of_smooth p M hM hd _
  let e := h.isoPullback ≪≫ (D.comapIso g).symm
  have he : e.hom ≫ (D.comap g).subschemeι = i := by
    change (h.isoPullback.hom ≫ (D.comapIso g).inv) ≫ (D.comap g).subschemeι = i
    rw [Category.assoc, D.comapIso_inv_subschemeι, h.isoPullback_hom_fst]
  have := isEquivalence_pullback_of_isIso e.hom
  rw [← he]
  exact isEquivalence_pullback_comp _ _

end AlgebraicGeometry.FiniteEtale
