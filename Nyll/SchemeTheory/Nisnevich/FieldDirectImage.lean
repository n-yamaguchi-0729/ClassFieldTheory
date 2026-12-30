/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.FieldSections
public import Nyll.SchemeTheory.Nisnevich.InverseImage
public import Nyll.SchemeTheory.Nisnevich.SectionBoundary

import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-! # Vanishing for Nisnevich sheaves on fields and their direct images

Every covering sieve of a field has a section. To pass to degree one
on another scheme, embed the direct image in the direct image of an
injective and use left exactness to compare cokernels. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

open Stacks.EtaleCohomology (smallEtaleBaseChange)

variable {K : Type u} [Field K]

/-- Positive Nisnevich cohomology of a field vanishes. -/
theorem field_cohomology_succ_eq_zero
    (F : Sheaf (Spec (.of K)).smallNisnevichTopology AddCommGrpCat.{u + 1})
    (n : ℕ) (a : Sheaf.H.{u + 1} F (n + 1)) : a = 0 := by
  induction n generalizing F with
  | zero =>
    let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F))
      (cokernel.condition (Injective.ι F))
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel (Injective.ι F) }
    let T := Scheme.Etale.mk (𝟙 (Spec (.of K)))
    have hT : IsTerminal T :=
      MorphismProperty.Over.mkIdTerminal (show MorphismProperty Scheme.{u} from @Etale) _
    have : Epi S.g := hS.epi_g
    have : IsIso T.hom := inferInstanceAs (IsIso (𝟙 (Spec (.of K))))
    obtain ⟨q, hq⟩ := Sheaf.H.sectionBoundary_surjective hT hS
      (fun _ => Subsingleton.elim _ _) a
    exact hq.symm.trans ((Sheaf.H.sectionBoundary_eq_zero_iff hT hS q).mpr
      (epi_surjective_field S.g T q))
  | succ n ih =>
    let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F))
      (cokernel.condition (Injective.ι F))
    have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel (Injective.ι F) }
    obtain ⟨q, hq⟩ := Sheaf.H.longSequence_exact₁ hS a (Subsingleton.elim _ _) rfl
    rw [ih S.X₃ q, map_zero] at hq
    exact hq.symm

/-- A sheaf pushed forward from a field has vanishing first Nisnevich
cohomology. The morphism can be the generic point of a scheme. -/
theorem field_directImage_h1_eq_zero
    {X : Scheme.{u}} (p : Spec (.of K) ⟶ X)
    (F : Sheaf (Spec (.of K)).smallNisnevichTopology AddCommGrpCat.{u + 1})
    (a : Sheaf.H.{u + 1} ((directImage p).obj F) 1) : a = 0 := by
  let G := directImage p
  have : PreservesLimitsOfSize.{0, 0} G := (imageAdjunction p).rightAdjoint_preservesLimits
  have : G.PreservesInjectiveObjects := directImage_preservesInjectives p
  let S := ShortComplex.mk (Injective.ι F) (cokernel.π (Injective.ι F))
    (cokernel.condition (Injective.ι F))
  have hS : S.ShortExact := { exact := ShortComplex.exact_cokernel (Injective.ι F) }
  have : Mono S.f := hS.mono_f
  have : Epi S.g := hS.epi_g
  have hGS : (S.map G).Exact :=
    hS.exact.map_of_mono_of_preservesKernel G hS.mono_f inferInstance
  let T := ShortComplex.mk (G.map S.f) (cokernel.π (G.map S.f))
    (cokernel.condition (G.map S.f))
  have hT : T.ShortExact := { exact := ShortComplex.exact_cokernel (G.map S.f) }
  have : Injective T.X₂ := G.injective_obj S.X₂
  let d : T.X₃ ⟶ G.obj S.X₃ :=
    cokernel.desc (G.map S.f) (G.map S.g) (S.map G).zero
  have : Mono d := hGS.mono_cokernelDesc
  let V := Scheme.Etale.mk (𝟙 X)
  have hV : IsTerminal V :=
    MorphismProperty.Over.mkIdTerminal (show MorphismProperty Scheme.{u} from @Etale) X
  obtain ⟨q, hq⟩ := Sheaf.H.sectionBoundary_surjective hV hT
    (fun _ => Subsingleton.elim _ _) a
  let W := (smallEtaleBaseChange p).obj V
  have : IsIso W.hom := inferInstanceAs (IsIso (pullback.snd (𝟙 X) p))
  let s : S.X₃.obj.obj (op W) := d.hom.app (op V) q
  obtain ⟨t, ht⟩ := epi_surjective_field S.g W s
  have ht' : T.g.hom.app (op V) t = q := by
    apply (AddCommGrpCat.mono_iff_injective (d.hom.app (op V))).mp inferInstance
    change ((T.g ≫ d).hom.app (op V)) t = d.hom.app (op V) q
    have hd : T.g ≫ d = G.map S.g := cokernel.π_desc _ _ _
    rw [hd]
    exact ht
  exact hq.symm.trans ((Sheaf.H.sectionBoundary_eq_zero_iff hV hT q).mpr ⟨t, ht'⟩)

end AlgebraicGeometry.Scheme.Nisnevich
