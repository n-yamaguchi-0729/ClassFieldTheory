/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ValuedFieldTheory.Valuation.Henselian.RelativeTrace
import StacksFrontier.RingTheory.Henselian.StrictHenselization.BaseChange

/-! # Minimality of the relative separable closure

An injective local map of valuation rings identifies the source with
the pullback to its fraction field. Over a dense base, its image therefore
contains every separable integer if the source is Henselian. -/

public section

namespace ValuationTheory.Henselian

variable {L : Type*} [Field L] {R : Type*} [CommRing R] [IsDomain R] [ValuationRing R]

/-- An injective local map of valuation rings induces an embedding of
fraction fields which pulls back the target valuation ring to the source. -/
theorem exists_fractionRing_lift_comap_equiv (F : Type*) [Field F] [Algebra R F]
    [IsFractionRing R F] {V : ValuationSubring L} (f : R →+* V) [IsLocalHom f]
    (hf : Function.Injective f) :
    ∃ i : F →+* L, (∀ r : R, i (algebraMap R F r) = (f r : L)) ∧
      ∃ e : R ≃+* V.comap i, ∀ r : R, (e r : F) = algebraMap R F r := by
  have hi : Function.Injective (V.subtype.comp f) := V.subtype_injective.comp hf
  let i : F →+* L := IsFractionRing.lift hi
  have hl (r : R) : i (algebraMap R F r) = (f r : L) :=
    IsFractionRing.lift_algebraMap hi r
  let g : R →+* V.comap i := (algebraMap R F).codRestrict _ (fun r => by
    change i (algebraMap R F r) ∈ V
    rw [hl]
    exact (f r).property)
  have hg : Function.Injective g := fun _ _ h =>
    IsFractionRing.injective R F (congrArg Subtype.val h)
  refine ⟨i, hl, RingEquiv.ofBijective g ⟨hg, ?_⟩, fun _ => rfl⟩
  intro z
  by_cases hz : (z : F) = 0
  · exact ⟨0, Subtype.ext ((map_zero (algebraMap R F)).trans hz.symm)⟩
  rcases ValuationRing.isInteger_or_isInteger R (z : F) with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨r, Subtype.ext hr⟩
  have hu : IsUnit (f r) := by
    refine isUnit_iff_exists_inv.mpr ⟨V.comapHom i z, Subtype.ext ?_⟩
    change (f r : L) * i z = 1
    rw [← hl, ← map_mul, hr, inv_mul_cancel₀ hz, map_one]
  obtain ⟨s, hs⟩ := isUnit_iff_exists_inv.mp (isUnit_of_map_unit f r hu)
  refine ⟨s, Subtype.ext (eq_of_inv_mul_eq_one ?_).symm⟩
  change (z : F)⁻¹ * algebraMap R F s = 1
  rw [← hr, ← map_mul, hs, map_one]

variable {K : Type*} [Field K] [Algebra K L]
    {Γ : Type*} [LinearOrderedCommGroupWithZero Γ] [Valued L Γ]

/-- A dense ground field forces every Henselian intermediate field
to contain the relative separable closure. -/
theorem separableClosure_le_of_denseRange (hd : DenseRange (algebraMap K L))
    (E : IntermediateField K L)
    [HenselianLocalRing ↥((Valued.v : Valuation L Γ).valuationSubring.comap
      (algebraMap E L))] : separableClosure K L ≤ E := by
  have hd' : DenseRange (algebraMap E L) :=
    DenseRange.of_comp (g := algebraMap K E) hd
  intro x hx
  have htop := (mem_separableClosure_iff.mp hx).tower_top E
  obtain ⟨y, rfl⟩ := IntermediateField.mem_bot.mp
    (separableClosure_eq_bot_of_denseRange hd' ▸ mem_separableClosure_iff.mpr htop)
  exact y.property

/-- A Henselian valuation ring embedded locally into the ambient valuation
ring over the dense ground field contains all relatively separable integers. -/
theorem mem_range_of_isSeparable_of_denseRange (hd : DenseRange (algebraMap K L))
    [HenselianLocalRing R]
    (f : R →+* (Valued.v : Valuation L Γ).valuationSubring) [IsLocalHom f]
    (hf : Function.Injective f)
    (g : (Valued.v : Valuation L Γ).valuationSubring.comap (algebraMap K L) →+* R)
    (hg : ∀ a, (f (g a) : L) = algebraMap K L (a : K))
    (x : (Valued.v : Valuation L Γ).valuationSubring) (hx : IsSeparable K (x : L)) :
    x ∈ Set.range f := by
  let V := (Valued.v : Valuation L Γ).valuationSubring
  let A := V.comap (algebraMap K L)
  let F := FractionRing R
  obtain ⟨i, hi, e, he⟩ := exists_fractionRing_lift_comap_equiv F f hf
  have hg' : Function.Injective g := fun a b h => Subtype.ext ((algebraMap K L).injective
    ((hg a).symm.trans ((congrArg (fun r => (f r : L)) h).trans (hg b))))
  have hinj : Function.Injective ((algebraMap R F).comp g) :=
    (IsFractionRing.injective R F).comp hg'
  let j : K →+* F := IsFractionRing.lift hinj
  have hij : i.comp j = algebraMap K L := by
    apply IsFractionRing.ringHom_ext (A := ↥A)
    intro a
    rw [RingHom.comp_apply, show j (algebraMap A K a) = algebraMap R F (g a) from
      IsFractionRing.lift_algebraMap hinj a, hi]
    exact hg a
  let : Algebra K F := j.toAlgebra
  let : Algebra F L := i.toAlgebra
  have : IsScalarTower K F L := IsScalarTower.of_algebraMap_eq' hij.symm
  have hd' : DenseRange (algebraMap F L) := by
    rw [← hij] at hd
    exact DenseRange.of_comp (g := j) hd
  have : HenselianLocalRing ↥(V.comap (algebraMap F L)) :=
    HenselianLocalRing.of_ringEquiv e
  obtain ⟨y, hy⟩ := IntermediateField.mem_bot.mp
    (separableClosure_eq_bot_of_denseRange hd' ▸ mem_separableClosure_iff.mpr (hx.tower_top F))
  let z : V.comap i := ⟨y, show i y ∈ V from hy.symm ▸ x.property⟩
  obtain ⟨r, hr⟩ := e.surjective z
  refine ⟨r, Subtype.ext ?_⟩
  rw [← hi, ← he, hr]
  exact hy

end ValuationTheory.Henselian
