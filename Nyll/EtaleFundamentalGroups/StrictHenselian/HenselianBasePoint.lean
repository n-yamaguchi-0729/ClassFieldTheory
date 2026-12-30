/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.StrictHenselian.OrdinaryHenselization
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkNormalDomain
public import Nyll.EtaleFundamentalGroups.StrictHenselian.GeometricStalkFlat
public import Nyll.SchemeTheory.Normalization.Normal
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap

/-! # Henselian charts retaining a finite residue field

A normal integral base with a finite-residue-field point admits a
henselian local chart with finite residue field. Its generic point maps
into every dense open, even one which omits the original point.
-/

public section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

namespace EtaleFundamentalGroups.StrictHenselian

/-- The ordinary henselization at the given point has finite residue
field and generic point above the generic point of the base. -/
theorem exists_henselian_chart {S : Scheme.{u}} [IsIntegral S] [IsNormalIntegral S]
    (w : S) [Finite (S.residueField w)] :
    ∃ (R : Type u) (_ : CommRing R) (_ : HenselianLocalRing R) (_ : IsDomain R)
      (_ : IsIntegrallyClosed R) (_ : Finite (ResidueField R)) (u : Spec (.of R) ⟶ S),
      IsDominant u := by
  let A := S.presheaf.stalk w
  let R := ordinaryHenselization A
  have : IsIntegrallyClosed A := IsNormalIntegral.stalk_isIntegrallyClosed w
  have : IsDomain R := inferInstanceAs
    (IsDomain (geometricStalk (Spec.map (CommRingCat.ofHom (residue A)))))
  have : IsIntegrallyClosed R := inferInstanceAs
    (IsIntegrallyClosed (geometricStalk (Spec.map (CommRingCat.ofHom (residue A)))))
  have : Finite (ResidueField R) :=
    Finite.of_equiv (S.residueField w) (ordinaryHenselizationResidueEquiv A).symm.toEquiv
  let u := Spec.map (CommRingCat.ofHom (ordinaryHenselizationMap A)) ≫ S.fromSpecStalk w
  refine ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    u, ⟨?_⟩⟩
  obtain ⟨a, ha⟩ : genericPoint S ∈ Set.range (S.fromSpecStalk w) := by
    rw [Scheme.range_fromSpecStalk]
    exact genericPoint_specializes _
  obtain ⟨b, hb⟩ := (RingHom.FaithfullyFlat.iff_flat_and_comap_surjective.mp
    (geometricStalkStructureMap_faithfullyFlat (residue A))).2 a
  have hu : u b = genericPoint S := (congrArg (S.fromSpecStalk w) hb).trans ha
  rw [DenseRange, dense_iff_inter_open]
  rintro U hU ⟨x, hx⟩
  exact ⟨genericPoint S, (genericPoint_specializes x).mem_open hU hx, b, hu⟩

end EtaleFundamentalGroups.StrictHenselian
