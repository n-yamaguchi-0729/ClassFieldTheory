/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.EtaleFundamentalGroups.Frobenius.Density
public import Nyll.EtaleFundamentalGroups.GeometricFiber.PointedCoverDegree

/-! # Descending density of individual Frobenius elements

One chooses a cover with degree prime to the order of the particular
finite quotient under consideration. No commutativity or normality of
the covering subgroup is needed.
-/

public section

universe u

open CategoryTheory CategoryTheory.PreGaloisCategory

namespace AlgebraicGeometry.FiniteEtale

variable {X : Scheme.{u}} [IsIntegral X] {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (z : Spec (.of Ω) ⟶ X)

/-- If the Frobenius elements are dense upstairs for covers of degrees
coprime to every prescribed modulus, they are dense downstairs. -/
theorem dense_fieldFrobeniusElements_of_coprime_covers
    (h : ∀ m : ℕ, 0 < m →
      ∃ (Y : Scheme.{u}) (_ : IsIntegral Y) (f : Y ⟶ X) (_ : IsFiniteEtale f)
        (L : Type u) (_ : Field L) (_ : IsSepClosed L) (y : Spec (.of L) ⟶ Y),
        Nat.Coprime (f.finrank ((y ≫ f) (IsLocalRing.closedPoint L))) m ∧
        Dense (fieldFrobeniusElements y)) :
    Dense (fieldFrobeniusElements z) := by
  intro g
  rw [mem_closure_iff]
  intro V hV hg
  let U := (fun a ↦ g * a) ⁻¹' V
  have hu : IsOpen U := hV.preimage (continuous_const.mul continuous_id)
  have h1 : 1 ∈ U := show g * 1 ∈ V from (mul_one g).symm ▸ hg
  obtain ⟨N, hn⟩ := ProCGroups.ProC.exists_openNormalSubgroup_sub_open_nhds_of_one hu h1
  let K : Subgroup π₁ᵉᵗ(z) := N
  have : N.toSubgroup.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hk : 0 < K.index := Subgroup.index_pos
  obtain ⟨Y, _, f, _, L, _, _, y, hc, hd⟩ := h K.index hk
  have : ConnectedSpace (mk f).left := inferInstanceAs (ConnectedSpace Y)
  let s := (nonempty_fiber_iso (y ≫ f) z).some
  let φ := fundamentalGroupHom f y
  let H := φ.toMonoidHom.range.map s.conjAut.toMonoidHom
  have hr : H.index = f.finrank ((y ≫ f) (IsLocalRing.closedPoint L)) := by
    exact (Subgroup.index_map_of_bijective (f := s.conjAut.toMonoidHom)
      s.conjAut.bijective φ.toMonoidHom.range).trans
      (fundamentalGroupHom_injective_and_index_eq_finrank (mk f) y).2
  have htop : H ⊔ K = ⊤ := Subgroup.index_eq_one.mp
    (Nat.eq_one_of_dvd_coprimes (hr.symm ▸ hc : Nat.Coprime H.index K.index)
      (Subgroup.index_dvd_of_le le_sup_left) (Subgroup.index_dvd_of_le le_sup_right))
  have hmem : g ∈ H ⊔ K := htop.symm ▸ Subgroup.mem_top g
  obtain ⟨_, ⟨_, ⟨a, rfl⟩, rfl⟩, b, hb, he⟩ := Subgroup.mem_sup_of_normal_right.mp hmem
  have ha : s.conjAut (φ a) ∈ V := by
    have ht : g * b⁻¹ ∈ V := hn (K.inv_mem hb)
    rw [← he, mul_inv_cancel_right] at ht
    exact ht
  obtain ⟨d, ⟨E, _, _, x, hx⟩, hv⟩ := hd.exists_mem_open
    (hV.preimage ((continuous_conjAut s).comp φ.continuous)) ⟨a, ha⟩
  exact ⟨_, hv, ((hx.map f).conjAut z s).mem⟩

end AlgebraicGeometry.FiniteEtale
