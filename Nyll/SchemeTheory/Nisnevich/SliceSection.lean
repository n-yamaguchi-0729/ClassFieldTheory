/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SliceBoundary

/-! # Section boundaries on an étale slice

Under the cohomology comparison the degree-zero map is the same
evaluation on both sites. Hence the boundary of a section can be
computed before or after restriction to the slice. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open AlgebraicGeometry.Scheme.Etale (smallEtaleCompose)

variable {X : Scheme.{u}} (P : X.Etale) {U V U' V' : P.left.Etale}
    {F G : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

local notation "C" => smallEtaleCompose P.hom
local notation "L" => extendFromTest P
local notation "J" => P.left.smallNisnevichTopology
local notation "K" => X.smallNisnevichTopology

theorem sliceCohomologyEquiv_zero (U : P.left.Etale) (a : cohomology ((C).obj U) F 0) :
    cohomologyZeroEquiv U ((restrictSheaf P).obj F) (sliceCohomologyEquiv P U F 0 a) =
      cohomologyZeroEquiv ((C).obj U) F a := by
  have e : Ext.addEquiv₀ (sliceCohomologyEquiv P U F 0 a) =
      (extendFromTestAdj P).homEquiv _ _ (extendFromTestFreeHom P U ≫ Ext.addEquiv₀ a) := by
    apply (Ext.mk₀_bijective _ _).injective
    rw [Ext.mk₀_addEquiv₀_apply, ← Adjunction.extEquiv_mk₀, ← Ext.mk₀_comp_mk₀,
      Ext.mk₀_addEquiv₀_apply]
    rfl
  exact (congrArg (sections U ((restrictSheaf P).obj F)) e).trans
    (extendFromTestFreeHom_sections P (Ext.addEquiv₀ a))

theorem sliceCohomologyEquiv_zero_symm (U : P.left.Etale)
    (s : F.obj.obj (op ((C).obj U))) :
    sliceCohomologyEquiv P U F 0 ((cohomologyZeroEquiv ((C).obj U) F).symm s) =
      (cohomologyZeroEquiv U ((restrictSheaf P).obj F)).symm s :=
  (cohomologyZeroEquiv U ((restrictSheaf P).obj F)).eq_symm_apply.mpr
    ((sliceCohomologyEquiv_zero P U _).trans
      ((cohomologyZeroEquiv ((C).obj U) F).apply_symm_apply s))

theorem sliceSupport_sectionBoundary (f : V ⟶ U) [Mono f] [Mono ((C).map f)]
    (s : F.obj.obj (op ((C).obj V))) :
    sliceSupport P f F 1 (supportSectionBoundary F ((C).map f) s) =
      supportSectionBoundary ((restrictSheaf P).obj F) f s :=
  (sliceSupport_connecting P f ((cohomologyZeroEquiv ((C).obj V) F).symm s)).trans
    (congrArg (connecting ((restrictSheaf P).obj F) f 0) (sliceCohomologyEquiv_zero_symm P V s))

end AlgebraicGeometry.Scheme.Nisnevich
