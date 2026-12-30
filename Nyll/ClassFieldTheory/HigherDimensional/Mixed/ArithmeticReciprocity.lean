/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.ClassFieldTheory.HigherDimensional.Mixed.SplitReciprocity
public import Nyll.SchemeTheory.Morphisms.IntegerRegular
public import Nyll.SchemeTheory.Morphisms.SmoothCurveChart
import StacksFrontier.AlgebraicGeometry.Properties.NormalConnectedIntegral

/-! # Kerz–Schmidt, Theorem 8.1, the exact reciprocity sequence

The induction uses relative dimension over the integers on the smooth
open. It never assumes regularity of a vertical compactification. -/

public section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HigherDimensionalClassFieldTheory.Wiesend.Mixed

private def SmoothCase (n : ℕ) : Prop :=
  ∀ {X : Scheme.{u}} [IsIntegral X] (p : X ⟶ Spec (.of (ULift.{u} ℤ)))
    [SmoothOfRelativeDimension n p] [LocallyOfFiniteType p] [IsSeparated p] [QuasiCompact p]
    {Ω : Type u} [Field Ω] [IsSepClosed Ω] (z : Spec (.of Ω) ⟶ X),
    ArithmeticSequence p z

private theorem smoothCase_induction (n : ℕ) : SmoothCase.{u} n := by
  induction n with
  | zero =>
    intro X _ p _ _ _ _ Ω _ _ z
    have : Etale p := (Etale.iff_smoothOfRelativeDimension_zero p).mpr inferInstance
    have := isNormal_of_isRegular _ (isRegular_of_smooth p inferInstance isRegular_spec_uliftInt)
    exact arithmeticSequence_curve p z p.arithmetic_dimension_le_one
  | succ n ih =>
    intro X _ p _ _ _ _ Ω _ _ z
    have : Smooth p := SmoothOfRelativeDimension.smooth (n + 1) p
    have := p.arithmetic_dominant
    have hX := isRegular_of_smooth p inferInstance isRegular_spec_uliftInt
    obtain ⟨U, S, a, q, r, _, _, _, _, _, _, _, ha, -⟩ :=
      exists_smooth_curve_chart p n (genericPoint X)
    have : Smooth r := SmoothOfRelativeDimension.smooth n r
    have := r.arithmetic_dominant
    have hS := isRegular_of_smooth r inferInstance isRegular_spec_uliftInt
    obtain ⟨D, V, B, e, l, g, b, s, _, _, _, _, _, _, _, _, _, _, _, he, hs, hb⟩ :=
      exists_arithmetic_split_chart r hS q
    have hB := isRegular_of_smooth b inferInstance hS
    have : IsDominant b := ⟨b.isOpenMap.isOpen_range.dense (Set.range_nonempty b)⟩
    have hr : EtaleReciprocity r := by
      intro C _ _ t _ L _ _ w
      have : SmoothOfRelativeDimension n (t ≫ r) := by
        simpa only [zero_add] using smoothOfRelativeDimension_comp 0 n t r
      exact ih (t ≫ r) w
    let y := V.algClosedPointHom (Classical.arbitrary V)
    have hi : (e ≫ a) ≫ p = l ≫ g ≫ b ≫ r := by
      rw [Category.assoc, ← ha, ← Category.assoc, he, Category.assoc, Category.assoc]
    have : QuasiCompact ((e ≫ a) ≫ p) := by rw [hi]; infer_instance
    have : QuasiCompact (e ≫ a) := QuasiCompact.of_comp (e ≫ a) p
    have : IsSeparated ((e ≫ a) ≫ p) := by rw [hi]; infer_instance
    apply arithmeticSequence_of_etale p hX (e ≫ a) y z
    simpa only [hi] using arithmeticSequence_of_split_family (b ≫ r) hB g l hb s hs
      (hr.change r b) y

variable {Ω : Type u} [Field Ω] [IsSepClosed Ω] {X : Scheme.{u}}
    (p : X ⟶ Spec (.of (ULift.{u} ℤ))) [LocallyOfFiniteType p] [IsSeparated p] [QuasiCompact p]
    (hX : IsRegular X) (z : Spec (.of Ω) ⟶ X)

include hX in
/-- Arithmetic reciprocity on a regular integral scheme dominant over
the integers, with no smoothness assumption at the bad primes. -/
theorem arithmeticSequence_of_dominant [IsIntegral X] [IsDominant p] :
    ArithmeticSequence p z := by
  obtain ⟨U, hx, hu, _⟩ := p.exists_smooth_arithmetic_open
  have : Nonempty U.toScheme := ⟨⟨_, hx⟩⟩
  have : IsAffine U.toScheme := hu
  have := isIntegral_of_isOpenImmersion U.ι
  obtain ⟨n, _⟩ := Smooth.exists_smoothOfRelativeDimension_of_preconnectedSpace (U.ι ≫ p)
  have : QuasiCompact U.ι := QuasiCompact.of_comp U.ι p
  let y := U.toScheme.algClosedPointHom (Classical.arbitrary U.toScheme)
  exact arithmeticSequence_of_etale p hX U.ι y z (smoothCase_induction n (U.ι ≫ p) y)

/-- A connected regular arithmetic scheme is integral. -/
theorem integral_of_connected_regular [ConnectedSpace X] (h : IsRegular X) : IsIntegral X := by
  have := ((isRegular_iff_regular_stalks _).mp h).1
  have := isNormal_of_isRegular _ h
  exact isIntegral_of_isNormal_of_connectedSpace _

/-- **Kerz–Schmidt, Theorem 8.1**, the reciprocity sequence for every
connected regular separated flat scheme of finite type over the integers.
The map is a quotient map with kernel the connected component of zero.
Use `ArithmeticSequence.componentEquiv` for the topological isomorphism. -/
theorem arithmetic_reciprocity [ConnectedSpace X] [Flat p] :
    letI := integral_of_connected_regular hX
    ArithmeticSequence p z := by
  let := integral_of_connected_regular hX
  have := p.arithmetic_dominant
  exact arithmeticSequence_of_dominant p hX z

end HigherDimensionalClassFieldTheory.Wiesend.Mixed
