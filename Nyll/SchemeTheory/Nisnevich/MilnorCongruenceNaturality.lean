/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Nyll.SchemeTheory.Nisnevich.MilnorCongruenceLocal

/-! # Naturality of Milnor congruences

Maps of pairs act on congruence subgroups and their quotients. Reduction
commutes with those maps on all rings, and gives an isomorphism on local
rings with proper ideals. -/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.RingMilnor

open Function

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
    (I : Ideal R) (J : Ideal S) (f : R →+* S) (h : I ≤ J.comap f) (n : ℕ)

/-- The induced map between congruence subgroups. -/
def congruenceMap (h : I ≤ J.comap f) : congruence I n →+ congruence J n :=
  ((map f n).comp (congruence I n).subtype).codRestrict _ (fun x =>
    map_congruence_le I J f h n ⟨x, x.property, rfl⟩)

theorem congruenceMap_val (x : congruence I n) : (congruenceMap I J f n h x).val =
    map f n x.val := rfl

theorem congruenceMap_id :
    congruenceMap I I (RingHom.id R) n le_rfl = AddMonoidHom.id _ := by
  exact AddMonoidHom.ext fun x => Subtype.ext (DFunLike.congr_fun (map_id R n) x.val)

theorem congruenceMap_comp (L : Ideal T) (g : S →+* T) (h' : J ≤ L.comap g) :
    congruenceMap I L (g.comp f) n (h.trans (Ideal.comap_mono h')) =
      (congruenceMap J L g n h').comp (congruenceMap I J f n h) := by
  apply AddMonoidHom.ext
  intro x
  apply Subtype.ext
  rw [AddMonoidHom.comp_apply, congruenceMap_val, congruenceMap_val, congruenceMap_val,
    map_comp, AddMonoidHom.comp_apply]

/-- The induced homomorphism on the two quotients of the symbol groups. -/
def mapModCongruence (h : I ≤ J.comap f) :
    K R n ⧸ congruence I n →+ K S n ⧸ congruence J n :=
  QuotientAddGroup.map _ _ (map f n)
    (AddSubgroup.map_le_iff_le_comap.mp (map_congruence_le I J f h n))

/-- Reduction of symbols, factored through the congruence quotient. -/
def reduceModCongruence : K R n ⧸ congruence I n →+ K (R ⧸ I) n :=
  QuotientAddGroup.lift _ (map (Ideal.Quotient.mk I) n) (congruence_le_ker I n)

theorem reduceModCongruence_mk (x : K R n) :
    reduceModCongruence I n (QuotientAddGroup.mk' _ x) = map (Ideal.Quotient.mk I) n x := rfl

theorem reduce_naturality :
    (map (Ideal.quotientMap J f h) n).comp (map (Ideal.Quotient.mk I) n) =
      (map (Ideal.Quotient.mk J) n).comp (map f n) := by
  rw [← map_comp, ← map_comp, Ideal.quotientMap_comp_mk h]

theorem reduceModCongruence_naturality :
    (map (Ideal.quotientMap J f h) n).comp (reduceModCongruence I n) =
      (reduceModCongruence J n).comp (mapModCongruence I J f n h) := by
  apply QuotientAddGroup.addMonoidHom_ext
  exact reduce_naturality I J f h n

variable [IsLocalRing R] (hI : I ≠ ⊤)

/-- Reduction identifies the quotient by the indicated symbols with the
Milnor group of the quotient ring. -/
def congruenceEquiv (hI : I ≠ ⊤) : K R n ⧸ congruence I n ≃+ K (R ⧸ I) n :=
  AddEquiv.ofBijective (reduceModCongruence I n) (by
    constructor
    · intro x y hxy
      obtain ⟨a, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      obtain ⟨b, rfl⟩ := QuotientAddGroup.mk'_surjective _ y
      rw [reduceModCongruence_mk, reduceModCongruence_mk] at hxy
      apply sub_eq_zero.mp
      rw [← map_sub]
      apply (QuotientAddGroup.eq_zero_iff _).mpr
      rw [← ker_map_quotient I n hI, AddMonoidHom.mem_ker, map_sub, hxy, sub_self]
    · intro x
      obtain ⟨y, rfl⟩ := map_quotient_surjective I n x
      exact ⟨QuotientAddGroup.mk' _ y, rfl⟩)

theorem congruenceEquiv_symbol (a : Fin n → Rˣ) :
    congruenceEquiv I n hI (QuotientAddGroup.mk' _ (symbol a)) =
      symbol (Units.map (Ideal.Quotient.mk I).toMonoidHom ∘ a) :=
  map_symbol _ _

theorem congruenceEquiv_naturality [IsLocalRing S] (hJ : J ≠ ⊤) :
    (map (Ideal.quotientMap J f h) n).comp (congruenceEquiv I n hI).toAddMonoidHom =
      (congruenceEquiv J n hJ).toAddMonoidHom.comp (mapModCongruence I J f n h) :=
  reduceModCongruence_naturality I J f h n

end AlgebraicGeometry.RingMilnor
