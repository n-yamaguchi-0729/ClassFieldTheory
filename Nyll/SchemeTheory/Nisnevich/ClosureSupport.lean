/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.OpenSequence
public import Nyll.SchemeTheory.Nisnevich.Punctures

/-! # Supports obtained by intersecting a point closure with an open -/

@[expose] public section

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

open CategoryTheory.Sheaf.Support TopologicalSpace Order

namespace AlgebraicGeometry.Scheme.Nisnevich

attribute [local instance] smallNisnevichGrothendieck

variable {X : Scheme.{u}} {A B C U V W : X.Opens}
    {F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}} {n : ℕ} {x : X}

section

variable (F)

/-- Cohomology on `U` with support in the closure of `x` intersected with `U`. -/
def ClosureH (x : X) (U : X.Opens) (n : ℕ) : Type (u + 1) :=
  RelH F (inf_le_left : U ⊓ awayPoint x ≤ U) n

instance closureH_addCommGroup (x : X) (U : X.Opens) (n : ℕ) :
    AddCommGroup (ClosureH F x U n) :=
  inferInstanceAs (AddCommGroup (RelH F (inf_le_left : U ⊓ awayPoint x ≤ U) n))

/-- Restriction preserving the point closure used to define the support. -/
def closureRes (x : X) (h : U ≤ V) (n : ℕ) :
    ClosureH F x V n →+ ClosureH F x U n :=
  relRes F (inf_le_left : U ⊓ awayPoint x ≤ U) inf_le_left (inf_le_inf_right _ h) h n

/-- The class on the ambient open. -/
def closureForget (x : X) (U : X.Opens) (n : ℕ) : ClosureH F x U n →+ OpenH F U n :=
  relForget F (inf_le_left : U ⊓ awayPoint x ≤ U) n

end

theorem closureRes_id (a : ClosureH F x U n) : closureRes F x (le_refl U) n a = a :=
  relRes_id (F := F) (inf_le_left : U ⊓ awayPoint x ≤ U) a

theorem closureRes_comp (h : U ≤ V) (k : V ≤ W) (a : ClosureH F x W n) :
    closureRes F x h n (closureRes F x k n a) = closureRes F x (h.trans k) n a :=
  relRes_comp (F := F) inf_le_left inf_le_left inf_le_left (inf_le_inf_right (awayPoint x) h) h
    (inf_le_inf_right (awayPoint x) k) k a

theorem closureForget_res (h : U ≤ V) (a : ClosureH F x V n) :
    closureForget F x U n (closureRes F x h n a) = openRes F h n (closureForget F x V n a) :=
  relForget_res (F := F) inf_le_left inf_le_left (inf_le_inf_right (awayPoint x) h) h a

theorem closureRes_bijective (x : X) (h : U ≤ V) (he : V ≤ U ⊔ awayPoint x)
    (F : Sheaf X.smallNisnevichTopology AddCommGrpCat.{u + 1}) (n : ℕ) :
    Function.Bijective (closureRes F x h n) := by
  unfold closureRes
  apply relRes_bijective_of_excision
  · exact inf_le_inf_left _ inf_le_right
  · intro z hz
    exact (he hz).imp_right (fun hx => ⟨hz, hx⟩)

theorem PointOne.mem_punctured (x : PointOne X) (S : Finset (closedPoints X)) :
    x.val ∈ punctured S :=
  (AlgebraicGeometry.Scheme.Nisnevich.mem_punctured S x.val).mpr fun p _ he =>
    x.not_isClosed (he ▸ mem_closedPoints_iff.mp p.property)

theorem PointOne.exists_punctured_subset [NoetherianSpace X] (x : PointOne X)
    (h : x.val ∈ U) : ∃ S : Finset (closedPoints X), punctured S ≤ U ⊔ awayPoint x.val := by
  obtain ⟨S, hs⟩ := exists_punctured (U ⊔ awayPoint x.val) (by
    intro z hz
    have he : x.val ⤳ z := by
      by_contra hn
      exact hz (Or.inr ((mem_awayPoint _ _).mpr hn))
    exact isClosed_of_strict_specialization x.property.le he (fun e => hz (Or.inl (e ▸ h))))
  exact ⟨S, hs.le⟩

end AlgebraicGeometry.Scheme.Nisnevich
