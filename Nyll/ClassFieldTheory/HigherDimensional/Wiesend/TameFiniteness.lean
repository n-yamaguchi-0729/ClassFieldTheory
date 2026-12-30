/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameAbelianMap
public import Nyll.ClassFieldTheory.HigherDimensional.Wiesend.TameGeometric
public import Nyll.GaloisCohomology.ProfiniteIntegers.DegreeSplitting
public import Nyll.ProCGroups.Abelian.OpenRange

/-! # The degree kernel and open images for normal varieties -/

public section

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.FiniteEtale
open ClassFormation LocalClassFieldTheory

namespace HigherDimensionalClassFieldTheory.Wiesend

open ProCGroups.Abelian

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [IsSepClosed Ω]
    {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of k))
    [LocallyOfFiniteType p] [QuasiCompact p] [IsSeparated p] (z : Spec (.of Ω) ⟶ X)

local notation "δ" => tameProfiniteDegree
local notation "K₀" a:max b:max => MonoidHom.ker (ContinuousMonoidHom.toMonoidHom (δ a b))
local notation "D" => Subgroup.toAddSubgroup'
  (MonoidHom.range (ContinuousMonoidHom.toMonoidHom (δ p z)))

/-- The image is open without a rational point or an assumption on the constants. -/
theorem isOpen_tameProfiniteDegree : IsOpen (Set.range (δ p z)) := by
  obtain ⟨d, hd⟩ := exists_positive_cycle p
  let a := tameQuotient p (cycles p d)
  have ha : 0 < tameDegree p a := by
    rwa [show a = tameQuotient p (cycles p d) from rfl, tameDegree_mk, degree_cycles]
  apply isOpen_degreeRange (δ p z) (show 0 < (tameDegree p a).toNat by omega)
  exact ⟨(tameReciprocity p z a).toMul, (tameDegree_reciprocity p z a).trans
    (by rw [← Int.cast_natCast, Int.toNat_of_nonneg ha.le])⟩

variable [IsNormal X]

/-- **Kerz–Schmidt 2.8.** Finiteness on a nonempty smooth open
passes to the entire normal variety, including its singular locus. -/
theorem finite_tameProfiniteDegree_ker : Finite (K₀ p z) := by
  obtain ⟨U, hu, hx, h⟩ := exists_isAffineOpen_mem_and_subset
    (p.genericPoint_mem_smoothLocus_of_perfectField (K := k))
  have : Nonempty U.toScheme := ⟨⟨_, hx⟩⟩
  have : IsAffine U.toScheme := hu
  have := isIntegral_of_isOpenImmersion U.ι
  have : QuasiCompact U.ι := QuasiCompact.of_comp U.ι p
  let q := U.ι ≫ p
  have : Smooth q := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ => h x.property
  let y := U.toScheme.algClosedPointHom (Classical.arbitrary U.toScheme)
  have : Finite (K₀ q y) := (tame_correspondence q y).sequence.finiteKernel
  let f := tameAbelianMap q p U.ι y z rfl
  have he (a) : δ p z (f a) = δ q y a := tameProfiniteDegree_map q p U.ι rfl y z a
  let t : (K₀ q y) → (K₀ p z) := fun a => ⟨f a, (he _).trans a.property⟩
  apply Finite.of_surjective t
  intro a
  obtain ⟨b, hb⟩ := surjective_tameAbelianMap q p U.ι rfl y z a.val
  exact ⟨⟨b, (he b).symm.trans ((congrArg (δ p z) hb).trans a.property)⟩, Subtype.ext hb⟩

/-- A topological product decomposition with the actual finite kernel,
including the index of the field of constants in the degree formula. -/
theorem tameAbelian_structure :
    Finite (K₀ p z) ∧ ∃ e : (Multiplicative ZHat × (K₀ p z)) ≃ₜ* TameAbelian p z,
      (∀ t b, (δ p z (e (t, b))).toAdd = zHatMulNat (D).index t.toAdd) ∧
        ∀ b, e (1, b) = b.val :=
  ⟨finite_tameProfiniteDegree_ker p z,
    exists_degree_product (δ p z) (isOpen_tameProfiniteDegree p z)⟩

/-- **Kerz–Schmidt 2.9(ii)** over finite fields. This applies in
particular to each normalization of a closed curve. -/
theorem isOpen_range_tameAbelianMap {Y : Scheme.{u}} [IsIntegral Y]
    (q : Y ⟶ Spec (.of k)) [LocallyOfFiniteType q] [QuasiCompact q] [IsSeparated q]
    (i : Y ⟶ X) [LocallyOfFiniteType i] (hi : i ≫ p = q)
    {L : Type u} [Field L] [IsSepClosed L] (y : Spec (.of L) ⟶ Y) :
    IsOpen (Set.range (tameAbelianMap q p i y z hi)) := by
  apply isOpen_range_of_comp _ (δ p z) (finite_tameProfiniteDegree_ker p z)
  have he : (δ p z).comp (tameAbelianMap q p i y z hi) = δ q y :=
    ContinuousMonoidHom.ext (tameProfiniteDegree_map q p i hi y z)
  rw [he]
  exact isOpen_tameProfiniteDegree q y

end HigherDimensionalClassFieldTheory.Wiesend
