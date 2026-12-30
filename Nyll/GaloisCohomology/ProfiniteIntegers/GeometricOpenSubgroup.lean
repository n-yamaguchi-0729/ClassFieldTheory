/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.ProfiniteIntegers.IntegralDensity
public import Nyll.ProCGroups.Abelian.DenseQuotient
public import Mathlib.Topology.Algebra.OpenSubgroup

/-! # Finite quotients of a geometric reciprocity group -/

public section

open ProCGroups.Abelian

namespace ClassFormation

variable {A G : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
    [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [TotallyDisconnectedSpace G]
    (d : A →+ ℤ) (ρ : A →+ Additive G) (δ : G →ₜ* Multiplicative ZHat)
    (hδ : ∀ a, (δ (ρ a).toMul).toAdd = (d a : ZHat))
    (hc : Continuous ρ) (hi : Function.Injective ρ) (hd : DenseRange ρ)
    (hk : IsCompact (d.ker : Set A))

include hδ hc hi hk in
/-- The pullback of the closure of the image recovers the entire open subgroup,
including subgroups of degree zero. -/
theorem ker_mod_closure_image (H : AddSubgroup A) (ho : IsOpen (H : Set A)) :
    let U := (H.toSubgroup.map ρ.toMultiplicativeLeft).topologicalClosure
    H = ((QuotientGroup.mk' U).toAdditive.comp ρ).ker := by
  intro U
  let f : Multiplicative A →ₜ* G := ⟨ρ.toMultiplicativeLeft, hc⟩
  ext a
  change a ∈ H ↔ (↑(f (Multiplicative.ofAdd a)) : G ⧸ U) = 1
  rw [QuotientGroup.eq_one_iff]
  refine ⟨fun h ↦ Subgroup.le_topologicalClosure _ ⟨Multiplicative.ofAdd a, h, rfl⟩, ?_⟩
  exact mem_of_mem_closure_reciprocity d.toMultiplicative f δ (fun x ↦ hδ x.toAdd)
    hi hk H.toSubgroup (H.isClosed_of_isOpen ho) (Multiplicative.ofAdd a)

include hδ hc hi hd hk in
/-- Every continuous map with finite image into a discrete group extends
uniquely to the profinite group. The target itself may be infinite. -/
theorem existsUnique_geometric_extension {T : Type*} [AddCommGroup T] [TopologicalSpace T]
    [DiscreteTopology T] (φ : A →+ T) (hφ : Continuous φ) [Finite (A ⧸ φ.ker)] :
    ∃! ψ : Additive G →+ T, Continuous ψ ∧ ψ.comp ρ = φ := by
  let U := (φ.ker.toSubgroup.map ρ.toMultiplicativeLeft).topologicalClosure
  have : IsClosed (U : Set G) := Subgroup.isClosed_topologicalClosure _
  have ho : IsOpen (φ.ker : Set A) := (isOpen_discrete ({0} : Set T)).preimage hφ
  have he := ker_mod_closure_image d ρ δ hδ hc hi hk φ.ker ho
  let e := quotientEquivOfDense ρ hd φ.ker U he
  have : Finite (G ⧸ U) := Finite.of_surjective (fun a ↦ (e a).toMul)
    (fun x ↦ ⟨e.symm (Additive.ofMul x), congrArg Additive.toMul (e.apply_symm_apply _)⟩)
  have : DiscreteTopology (G ⧸ U) :=
    DiscreteTopology.of_finite_of_isClosed_singleton fun _ ↦ isClosed_singleton
  let u := (QuotientAddGroup.lift φ.ker φ le_rfl).comp e.symm.toAddMonoidHom
  let ψ := u.comp (QuotientGroup.mk' U).toAdditive
  have hu : Continuous (fun x : G ⧸ U ↦ u (Additive.ofMul x)) := continuous_of_discreteTopology
  have hψ : Continuous ψ := hu.comp (QuotientGroup.continuous_mk (N := U))
  have hp : ψ.comp ρ = φ := by
    ext a
    change u (e (QuotientAddGroup.mk' φ.ker a)) = _
    unfold u
    rw [AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, e.symm_apply_apply]
    rfl
  refine ⟨ψ, ⟨hψ, hp⟩, ?_⟩
  rintro g ⟨hg, h⟩
  exact DFunLike.coe_injective (hd.equalizer hg hψ (DFunLike.congr_fun (h.trans hp.symm) |> funext))

end ClassFormation
