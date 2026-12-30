/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.Coefficients

/-! # Relative Nisnevich sheaves and changes of ideal -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.Nisnevich

variable {X : Scheme.{u}} {I J L : X.IdealSheafData}

variable (A : CommRingCat.{u} ⥤ AddCommGrpCat.{u})

/-- The relative coefficient sheaf is the kernel of reduction in the
abelian category of Nisnevich sheaves. -/
abbrev relative (I : X.IdealSheafData) := kernel (reduce A I)

/-- Passing to a weaker congruence condition gives a monomorphism of
relative coefficient sheaves. -/
def relax (h : I ≤ J) : relative A I ⟶ relative A J :=
  kernel.lift _ (kernel.ι (reduce A I)) <| by
    rw [← reduce_comp A h, ← Category.assoc, kernel.condition, zero_comp]

theorem relax_ι (h : I ≤ J) : relax A h ≫ kernel.ι (reduce A J) = kernel.ι (reduce A I) :=
  kernel.lift_ι _ _ _

theorem mono_relax (h : I ≤ J) : Mono (relax A h) := mono_of_mono_fac (relax_ι A h)

theorem relax_id (I : X.IdealSheafData) : relax A (le_refl I) = 𝟙 (relative A I) := by
  rw [← cancel_mono (kernel.ι (reduce A I)), relax_ι, Category.id_comp]

theorem relax_comp (h : I ≤ J) (g : J ≤ L) : relax A (h.trans g) = relax A h ≫ relax A g := by
  rw [← cancel_mono (kernel.ι (reduce A L)), relax_ι, Category.assoc, relax_ι, relax_ι]

variable {A} {B : CommRingCat.{u} ⥤ AddCommGrpCat.{u}}

/-- A natural coefficient isomorphism descends to relative kernels. -/
def relativeIso (e : A ≅ B) (I : X.IdealSheafData) : relative A I ≅ relative B I :=
  let t := (coefficients X).mapIso e
  kernel.mapIso (reduce A I) (reduce B I) (t.app _) (t.app _) (t.hom.naturality _)

theorem relativeIso_ι (e : A ≅ B) (I : X.IdealSheafData) :
    (relativeIso e I).hom ≫ kernel.ι (reduce B I) =
      kernel.ι (reduce A I) ≫ ((coefficients X).map e.hom).app (op (underlying X)) :=
  kernel.lift_ι _ _ _

theorem relativeIso_relax (e : A ≅ B) (h : I ≤ J) :
    (relativeIso e I).hom ≫ relax B h = relax A h ≫ (relativeIso e J).hom := by
  rw [← cancel_mono (kernel.ι (reduce B J)), Category.assoc, Category.assoc, relax_ι,
    relativeIso_ι, relativeIso_ι, ← Category.assoc, relax_ι]

end AlgebraicGeometry.Scheme.Nisnevich
