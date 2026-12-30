/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorSupportEtaleStalk
public import Nyll.SchemeTheory.Nisnevich.PointExcisionBase

/-! # Local conditions at a branch split by an étale chart

An open retraction suffices to descend the maximal ideal equality and
the surjectivity on residue fields from the chart to the branch map.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IsLocalRing Additive

namespace AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport

open TopologicalSpace RingMilnor Order

variable {X Y : Scheme.{u}}

theorem pointed_stalk_of_retract {R S T U : Type u}
    [CommRing R] [CommRing S] [CommRing T] [CommRing U]
    [IsLocalRing R] [IsLocalRing S] [IsLocalRing T] [IsLocalRing U]
    (f : R →+* S) (g : S →+* T) (h : T →+* U) [IsLocalHom f] [IsLocalHom g]
    (he : Function.Bijective (h.comp g))
    (hm : (maximalIdeal R).map (g.comp f) = maximalIdeal T)
    (hs : Function.Surjective (ResidueField.map (g.comp f))) :
    (maximalIdeal R).map f = maximalIdeal S ∧ Function.Surjective (ResidueField.map f) := by
  constructor
  · have hh : Function.Surjective h := fun a => by
      obtain ⟨b, hb⟩ := he.surjective a
      exact ⟨g b, hb⟩
    apply (Ideal.relIsoOfBijective (h.comp g) he).symm.injective
    change ((maximalIdeal R).map f).map (h.comp g) = (maximalIdeal S).map (h.comp g)
    have hm' : ((maximalIdeal R).map f).map g = maximalIdeal T := by rw [Ideal.map_map, hm]
    rw [← Ideal.map_map, hm',
      map_maximalIdeal_of_surjective h hh, map_maximalIdeal_of_surjective _ he.surjective]
  · rw [ResidueField.map_comp] at hs
    intro a
    obtain ⟨b, hb⟩ := hs (ResidueField.map g a)
    exact ⟨b, (ResidueField.map g).injective hb⟩

theorem pointed_of_open_retract {T W : Scheme.{u}} (r : Y ⟶ X) (v : T ⟶ Y) (u : W ⟶ T)
    [IsOpenImmersion (u ≫ v)] [Etale (v ≫ r)] (a : W)
    (hs : Function.Surjective ((v ≫ r).residueFieldMap (u a)).hom) :
    (maximalIdeal (X.presheaf.stalk (r (v (u a))))).map (r.stalkMap (v (u a))).hom =
      maximalIdeal (Y.presheaf.stalk (v (u a))) ∧
      Function.Surjective (ResidueField.map (r.stalkMap (v (u a))).hom) := by
  have he := ConcreteCategory.bijective_of_isIso ((u ≫ v).stalkMap a)
  have hm := map_maximalIdeal_of_etale (v ≫ r) (u a)
  rw [Scheme.Hom.stalkMap_comp] at he hm
  rw [Scheme.residueFieldMap_comp] at hs
  refine pointed_stalk_of_retract (r.stalkMap (v (u a))).hom (v.stalkMap (u a)).hom
    (u.stalkMap a).hom he hm ?_
  rw [ResidueField.map_comp]
  exact hs

end AlgebraicGeometry.Scheme.Nisnevich.MilnorSupport
