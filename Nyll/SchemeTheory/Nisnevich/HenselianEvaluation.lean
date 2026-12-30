/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.SplitEvaluation
public import Nyll.SchemeTheory.Nisnevich.LocalVanishing
public import Nyll.SchemeTheory.Etale.HenselianLocalSection

/-! # Nisnevich cohomology of a henselian local scheme

Any covering of a henselian local test object contains the identity,
by the lifting property at the closed point. In particular sheafification
preserves its sections and all positive cohomology vanishes. -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {U : X.Etale}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ}

theorem cohomology_eq_zero_of_split
    (h : ∀ S : Sieve U, S ∈ X.smallNisnevichTopology U → S (𝟙 U))
    (a : cohomology U F (n + 1)) : a = 0 := by
  let S : Sieve U :=
    { arrows := fun _ g => res F g (n + 1) a = 0
      downward_closed := by
        intro V W g hg f
        rw [← res_comp, hg, map_zero] }
  have hS : S ∈ X.smallNisnevichTopology U := by
    intro K _ x
    obtain ⟨V, g, y, hy, hg⟩ := cohomology_locally_zero x n a
    exact ⟨V, g, hg, y, hy⟩
  exact (res_id a).symm.trans (h S hS)

theorem cohomology_eq_zero_of_field {K : Type u} [Field K]
    (e : Spec (.of K) ≅ U.left) (a : cohomology U F (n + 1)) : a = 0 :=
  cohomology_eq_zero_of_split (id_mem_of_field e) a

variable {R : Type u} [CommRing R] [HenselianLocalRing R] (e : Spec (.of R) ≅ U.left)

include e

theorem id_mem_of_henselian (S : Sieve U) (hS : S ∈ X.smallNisnevichTopology U) : S (𝟙 U) := by
  let r := Spec.map (CommRingCat.ofHom (IsLocalRing.residue R))
  obtain ⟨V, g, hg, y, hy⟩ := hS (r ≫ e.hom)
  have : Etale g.left := by
    have : Etale (g.left ≫ U.hom) := by
      rw [show g.left ≫ U.hom = V.hom from MorphismProperty.Over.w g]
      infer_instance
    exact Etale.of_comp _ U.hom
  obtain ⟨s, ⟨hs, _⟩, _⟩ := Etale.existsUnique_lift_of_henselianLocalRing R g.left e.hom y hy
  exact id_mem_of_split hg (e.inv ≫ s) (by rw [Category.assoc, hs, e.inv_hom_id])

theorem toSheafify_bijective_of_henselian
    (P : X.Etaleᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :
    Function.Bijective ((toSheafify X.smallNisnevichTopology P).app (op U)) :=
  toSheafify_bijective_of_split (id_mem_of_henselian e) P

theorem cohomology_eq_zero_of_henselian (a : cohomology U F (n + 1)) : a = 0 :=
  cohomology_eq_zero_of_split (id_mem_of_henselian e) a

end AlgebraicGeometry.Scheme.Nisnevich
