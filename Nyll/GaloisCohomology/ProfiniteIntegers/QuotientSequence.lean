/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.GaloisCohomology.ProfiniteIntegers.GeometricSequence
public import Nyll.ProCGroups.Topologies.ContinuousMulEquiv

/-! # Descent of the geometric sequence through inertia

The image of the subgroup killed on the class side must be exactly
the kernel on the profinite side. Compactness is only used in degree zero.
-/

public section

open Multiplicative

namespace ClassFormation

variable {A G B : Type*} [Group A] [Group G] [Group B]
    [TopologicalSpace A]
    [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace B] [IsTopologicalGroup B] [CompactSpace B] [T2Space B]
    [TotallyDisconnectedSpace B]

/-- A quotient by a subgroup of degree zero with matching inertia kernel
inherits the arithmetic exact sequence and the geometric homeomorphism.
The two maps are specified on every element of the original groups. -/
theorem geometric_sequence_quotient (d : A →* Multiplicative ℤ)
    (f : A →ₜ* G) (δ : G →ₜ* Multiplicative ZHat)
    (hδ : ∀ a, (δ (f a)).toAdd = ((d a).toAdd : ZHat))
    (hi : Function.Injective f) (hd : DenseRange f) (hc : IsCompact (d.ker : Set A))
    {t : A} (ht : 0 < (d t).toAdd) (p : G →ₜ* B) (hp : Function.Surjective p)
    (H : Subgroup A) [H.Normal] (hH : H ≤ d.ker) (he : H.map f.toMonoidHom = p.toMonoidHom.ker) :
    let q := QuotientGroup.mk' H
    let r := QuotientGroup.lift H d hH
    ∃ (ρ : A ⧸ H →ₜ* B) (D : B →ₜ* Multiplicative ZHat),
      (∀ a, ρ (q a) = p (f a)) ∧ (∀ g, D (p g) = δ g) ∧
      Function.Injective ρ ∧ DenseRange ρ ∧ Function.MulExact ρ (degreeDefect D) ∧
      Function.Surjective (degreeDefect D) ∧
      ∃ e : r.ker ≃ₜ* D.toMonoidHom.ker, ∀ a, (e a).val = ρ a.val := by
  intro q r
  have hpδ : p.toMonoidHom.ker ≤ δ.toMonoidHom.ker := by
    rw [← he]
    rintro _ ⟨a, ha, rfl⟩
    change δ (f a) = 1
    apply Multiplicative.ext
    rw [hδ, MonoidHom.mem_ker.mp (hH ha), toAdd_one, Int.cast_zero, toAdd_one]
  let D₀ := p.toMonoidHom.liftOfSurjective hp ⟨δ.toMonoidHom, hpδ⟩
  have hD (g : G) : D₀ (p g) = δ g :=
    MonoidHom.liftOfRightInverse_comp_apply p.toMonoidHom
      (Function.surjInv hp) (Function.rightInverse_surjInv hp) ⟨δ.toMonoidHom, hpδ⟩ g
  have hcont : Continuous D₀ := by
    have hquot : Topology.IsQuotientMap p :=
      p.continuous.isClosedMap.isQuotientMap p.continuous hp
    rw [hquot.continuous_iff]
    rw [show (D₀ ∘ p) = δ from funext hD]
    exact δ.continuous
  let D : B →ₜ* Multiplicative ZHat := ⟨D₀, hcont⟩
  have hf : H ≤ (p.toMonoidHom.comp f.toMonoidHom).ker := by
    intro a ha
    have hm : f a ∈ H.map f.toMonoidHom := ⟨a, ha, rfl⟩
    rw [he] at hm
    exact hm
  let ρ₀ := QuotientGroup.lift H (p.toMonoidHom.comp f.toMonoidHom) hf
  let ρ : A ⧸ H →ₜ* B := ⟨ρ₀, (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr
    (p.continuous.comp f.continuous)⟩
  have hρ (a : A) : ρ (q a) = p (f a) := rfl
  have hinj : Function.Injective ρ := by
    apply (injective_iff_map_eq_one ρ).mpr
    intro x hx
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective H x
    have ha : f a ∈ H.map f.toMonoidHom := he.symm ▸
      (show f a ∈ p.toMonoidHom.ker from hx)
    obtain ⟨b, hb, h⟩ := ha
    exact (QuotientGroup.eq_one_iff _).mpr (hi h ▸ hb)
  have hdense : DenseRange ρ :=
    DenseRange.of_comp (g := q) (hp.denseRange.comp hd p.continuous)
  have hdg (x : A ⧸ H) : (D (ρ x)).toAdd = ((r x).toAdd : ZHat) := by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective H x
    change (D₀ (p (f a))).toAdd = ((d a).toAdd : ZHat)
    rw [hD, hδ]
  have hq : (r.ker : Set (A ⧸ H)) = q '' (d.ker : Set A) := by
    ext x
    obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective H x
    constructor
    · exact fun h ↦ ⟨a, h, rfl⟩
    · rintro ⟨b, hb, heq⟩
      rw [← heq]
      exact hb
  have hcomp : IsCompact (r.ker : Set (A ⧸ H)) := by
    rw [hq]
    exact hc.image QuotientGroup.continuous_mk
  have him : IsClosed (r.ker.map ρ.toMonoidHom : Set B) :=
    (hcomp.image ρ.continuous).isClosed
  obtain ⟨hex, hs, e, hE⟩ :=
    geometric_sequence r ρ.toMonoidHom D hdg hinj hdense him (t := q t) ht
  have : CompactSpace r.ker := isCompact_iff_compactSpace.mp hcomp
  have hce : Continuous e := by
    apply Continuous.subtype_mk
    exact (show (fun a ↦ (e a).val) = fun a ↦ ρ a.val from funext hE) ▸
      ρ.continuous.comp continuous_subtypeVal
  exact ⟨ρ, D, hρ, hD, hinj, hdense, hex, hs,
    ProCGroups.ContinuousMulEquiv.ofBijectiveCompactToT2 e.toMonoidHom hce e.bijective, hE⟩

end ClassFormation
