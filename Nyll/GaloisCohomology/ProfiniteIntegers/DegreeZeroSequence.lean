/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.ProfiniteIntegers.DegreeZeroRestriction

/-! # Exactness of the full sequence from surjectivity in degree zero -/

public section

namespace ClassFormation

variable {A G : Type*} [AddCommGroup A] [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (d : A →+ ℤ) (ρ : A →+ Additive G) (δ : G →ₜ* Multiplicative ZHat)
    (hδ : ∀ a, (δ (ρ a).toMul).toAdd = (d a : ZHat))

local notation "D" => MonoidHom.toAdditiveLeft δ.toMonoidHom

/-- For finite fields with a larger field of constants, an integral
profinite degree need not run over all of ℤ. Density implies that it
already occurs as a degree on the source. -/
theorem exact_of_surjective_degree_zero (hd : DenseRange ρ) {t : A} (ht : 0 < d t)
    (hs : Function.Surjective (degreeZeroRestriction d ρ δ hδ)) :
    Function.Exact ρ (degreeModInt.comp D) := by
  intro x
  rw [AddMonoidHom.comp_apply, degreeModInt_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    obtain ⟨U, _⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (G := G) isOpen_univ (Set.mem_univ _)
    obtain ⟨a, ha, _⟩ := exists_degree_representative d.toMultiplicative
      ρ.toMultiplicativeLeft δ (fun b ↦ hδ b.toAdd)
      (t := Multiplicative.ofAdd t) ht U (x := x.toMul) (hd x) n hn.symm
    change d a.toAdd = n at ha
    have hx : x - ρ a.toAdd ∈ (D).ker := by
      rw [AddMonoidHom.mem_ker, map_sub, show D (ρ a.toAdd) = _ from hδ a.toAdd, ha,
        sub_eq_zero]
      exact hn.symm
    obtain ⟨b, hb⟩ := hs ⟨_, hx⟩
    refine ⟨b.val + a.toAdd, ?_⟩
    rw [map_add, show ρ b.val = x - ρ a.toAdd from congrArg Subtype.val hb, sub_add_cancel]
  · rintro ⟨a, rfl⟩
    exact ⟨_, (hδ a).symm⟩

end ClassFormation
