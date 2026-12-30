/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorFieldNormTower

/-! # Transfers along explicit field maps in a blow-up diagram -/

@[expose] public section

noncomputable section

universe u

open IsLocalRing Stacks.Chow Polynomial

namespace AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup

variable {R : Type u} [CommRing R] [IsDomain R] [IsNoetherianRing R]

open Module

/-- Transitivity on all finite towers of the relevant weight. -/
def NormTower (n : ℕ) : Prop :=
  ∀ (F E L : Type u) [Field F] [Field E] [Field L] [Algebra F E] [Algebra E L]
    [Algebra F L] [IsScalarTower F E L] [FiniteDimensional F E] [FiniteDimensional E L]
    [FiniteDimensional F L] (x : K L n),
    fieldNorm F E n (fieldNorm E L n x) = fieldNorm F L n x

theorem tower_zero : NormTower.{u} 0 := by
  intro F E L _ _ _ _ _ _ _ _ _ _ x
  exact fieldNorm_trans_zero F E L x

theorem tower_one : NormTower.{u} 1 := by
  intro F E L _ _ _ _ _ _ _ _ _ _ x
  exact fieldNorm_trans_one F E L x

variable {F E L : Type u} [Field F] [Field E] [Field L]
    {n : ℕ} {f : F →+* E} {g : E →+* L}

/-- The norm written with an explicit finite field map, for comparing diagrams of fields. -/
def transfer (f : F →+* E) (hf : f.Finite) (n : ℕ) : K E n →+ K F n :=
  letI := f.toAlgebra
  letI : FiniteDimensional F E := hf
  fieldNorm F E n

theorem transfer_algebraMap [Algebra F E] [FiniteDimensional F E]
    (hf : (algebraMap F E).Finite) (n : ℕ) :
    transfer (algebraMap F E) hf n = fieldNorm F E n := by
  unfold transfer
  have h : ∀ (A B : Algebra F E) (_ : A = B)
      (hA : letI := A; FiniteDimensional F E)
      (hB : letI := B; FiniteDimensional F E),
      @fieldNorm F E _ _ A hA n = @fieldNorm F E _ _ B hB n := by
    rintro A _ rfl hA hB
    rfl
  exact h _ _ toAlgebra_algebraMap hf _

theorem transfer_congr {f' : F →+* E} {hf : f.Finite} {hf' : f'.Finite}
    (h : f = f') (n : ℕ) : transfer f hf n = transfer f' hf' n := by
  subst f'
  rfl

theorem transfer_tower (ht : NormTower.{u} n) (hf : f.Finite) (hg : g.Finite) (x : K L n) :
    transfer f hf n (transfer g hg n x) = transfer (g.comp f) (hg.comp hf) n x := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := (g.comp f).toAlgebra
  have : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional F E := hf
  have : FiniteDimensional E L := hg
  have : FiniteDimensional F L := hg.comp hf
  exact ht F E L x

theorem transfer_equiv (e : F ≃+* E) (he : e.toRingHom.Finite) (x : K E n) :
    transfer e.toRingHom he n x = RingMilnor.map e.symm.toRingHom n x := by
  let := e.toRingHom.toAlgebra
  have : FiniteDimensional F E := he
  have h : Function.Bijective (algebraMap F E) := e.bijective
  have he' : RingEquiv.ofBijective (algebraMap F E) h = e := by ext; rfl
  exact (fieldNorm_of_bijective F E h x).trans (by rw [he'])

theorem transfer_map (hf : f.Finite) (h : Function.Bijective f) (x : K F n) :
    transfer f hf n (RingMilnor.map f n x) = x := by
  let e := RingEquiv.ofBijective f h
  have he : e.toRingHom.Finite := hf
  change transfer e.toRingHom he n (RingMilnor.map e.toRingHom n x) = x
  rw [transfer_equiv e he, ← AddMonoidHom.comp_apply, ← map_comp,
    show e.symm.toRingHom.comp e.toRingHom = RingHom.id F from RingHom.ext e.symm_apply_apply,
    map_id, AddMonoidHom.id_apply]

theorem transfer_square (ht : NormTower.{u} n) {c : F →+* L}
    (hf : f.Finite) (hc : c.Finite) (hg : Function.Bijective g)
    (h : g.comp f = c) (x : K E n) :
    transfer c hc n (RingMilnor.map g n x) = transfer f hf n x := by
  have hgf := RingHom.Finite.of_surjective g hg.surjective
  rw [transfer_congr (hf' := hgf.comp hf) h.symm, ← transfer_tower ht hf hgf, transfer_map _ hg]

end AlgebraicGeometry.RingMilnor.Surface.Gersten.Blowup
