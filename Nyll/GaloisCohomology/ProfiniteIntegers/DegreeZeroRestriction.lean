/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.ProfiniteIntegers.GeometricExact
public import Nyll.ProCGroups.Abelian.DegreeOpenSubgroups

/-! # Density and the open subgroup correspondence in degree zero -/

@[expose] public section

noncomputable section

open ProCGroups.Abelian

namespace ClassFormation

variable {A G : Type*} [AddCommGroup A] [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
    (d : A →+ ℤ) (ρ : A →+ Additive G) (δ : G →ₜ* Multiplicative ZHat)
    (hδ : ∀ a, (δ (ρ a).toMul).toAdd = (d a : ZHat))

local notation "D" => MonoidHom.toAdditiveLeft δ.toMonoidHom

/-- Restriction of a degree-preserving homomorphism to the two kernels. -/
def degreeZeroRestriction : d.ker →+ (D).ker :=
  (ρ.comp d.ker.subtype).codRestrict _ fun a ↦ by
    change D (ρ a.val) = 0
    exact (hδ a.val).trans (by rw [AddMonoidHom.mem_ker.mp a.property, Int.cast_zero])

local notation "r" => degreeZeroRestriction d ρ δ hδ

/-- Density on the whole group implies density on the two degree-zero
subgroups. Neither compactness nor injectivity of the source is needed. -/
theorem denseRange_degreeZeroRestriction (hd : DenseRange ρ)
    {t : A} (ht : 0 < d t) : DenseRange r := by
  intro x
  apply mem_closure_iff.mpr
  intro U hU hx
  obtain ⟨V, hv, rfl⟩ := isOpen_induced_iff.mp hU
  let S := {g : G | Additive.ofMul (x.val.toMul * g) ∈ V}
  have ho : IsOpen S := hv.preimage (continuous_ofMul.comp (continuous_const.mul continuous_id))
  have hs : 1 ∈ S := by
    change Additive.ofMul (x.val.toMul * 1) ∈ V
    rw [mul_one, ofMul_toMul]
    exact hx
  obtain ⟨N, hn⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one ho hs
  have he : (δ x.val.toMul).toAdd = ((0 : ℤ) : ZHat) := by
    rw [Int.cast_zero]
    exact x.property
  obtain ⟨a, ha, hu⟩ := exists_degree_representative d.toMultiplicative
    ρ.toMultiplicativeLeft δ (fun b ↦ hδ b.toAdd)
    (t := Multiplicative.ofAdd t) ht N (x := x.val.toMul) (hd x.val) 0 he
  have h := hn hu
  change Additive.ofMul (x.val.toMul * (x.val.toMul⁻¹ * (ρ a.toAdd).toMul)) ∈ V at h
  rw [mul_inv_cancel_left, ofMul_toMul] at h
  exact ⟨_, h, ⟨⟨a.toAdd, ha⟩, rfl⟩⟩

omit [IsTopologicalGroup G] [TotallyDisconnectedSpace G] in
theorem compactSpace_degreeKernel : CompactSpace (D).ker := by
  have hc : Continuous D := continuous_toAdd.comp (δ.continuous.comp continuous_toMul)
  have hk : IsClosed ((D).ker : Set (Additive G)) := isClosed_eq hc continuous_const
  exact isCompact_iff_compactSpace.mp hk.isCompact

end ClassFormation
