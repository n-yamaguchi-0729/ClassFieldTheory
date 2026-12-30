/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorCongruencePresheaf
public import Nyll.SchemeTheory.Nisnevich.SectionExactness
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.CategoryTheory.Sites.Abelian

/-! # Short exact reduction sequence of Milnor sheaves

Restriction to a closed subscheme is an epimorphism of Nisnevich sheaves
in every degree. Its kernel is the relative coefficient sheaf. The
sequence is natural for changes of the defining ideal sheaf, including
nilpotent thickenings of a modulus. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.Nisnevich

open RingMilnor

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} (I : X.IdealSheafData) (n : ℕ)

/-- Reduction of Milnor coefficients is a Nisnevich epimorphism. -/
theorem epi_reduce_milnor : Epi (reduce (symbolsFunctor n) I) := by
  apply (Sheaf.isLocallySurjective_iff_epi' AddCommGrpCat.{u + 1} _).mp
  exact (Presheaf.isLocallySurjective_presheafToSheaf_map_iff
    X.smallNisnevichTopology (milnorReduction I n)).mpr (isLocallySurjective_milnorReduction I n)

/-- Relative, absolute and restricted Milnor sheaves in the usual order. -/
abbrev milnorSequence := ShortComplex.kernelSequence (reduce (symbolsFunctor n) I)

theorem milnorSequence_shortExact : (milnorSequence I n).ShortExact where
  exact := ShortComplex.kernelSequence_exact _
  mono_f := inferInstanceAs (Mono (kernel.ι (reduce (symbolsFunctor n) I)))
  epi_g := epi_reduce_milnor I n

/-- Exactness on sections at the absolute term. Lifts at the third
term are guaranteed locally, as expressed by the sheaf epimorphism. -/
theorem milnorSequence_exact_sections (V : X.Etale) :
    Function.Exact ((kernel.ι (reduce (symbolsFunctor n) I)).hom.app (op V))
      ((reduce (symbolsFunctor n) I).hom.app (op V)) :=
  Sheaf.exact_sections_of_mono (milnorSequence_shortExact I n).exact V

variable {I} {J : X.IdealSheafData}

/-- Enlarging the ideal induces a morphism of the reduction sequences.
Its first arrow is relaxation and its middle arrow is the identity. -/
def milnorSequenceMap (h : I ≤ J) : milnorSequence I n ⟶ milnorSequence J n :=
  ShortComplex.homMk (relax (symbolsFunctor n) h) (𝟙 _) (reduceFurther (symbolsFunctor n) h)
    ((relax_ι (symbolsFunctor n) h).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (reduce_comp (symbolsFunctor n) h).symm)

end AlgebraicGeometry.Scheme.Nisnevich
