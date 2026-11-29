module

public import LeinsterGroup.Defs
import Mathlib.Data.Fintype.EquivFin

@[expose] public section

namespace LeinsterGroup

abbrev Normals (G : Type*) [Group G] := {H : Subgroup G // H.Normal}

def whole (G : Type*) [Group G] : Normals G := ⟨⊤, inferInstance⟩

noncomputable def normalSum (G : Type*) [Group G] [Fintype G] : ℕ :=
  open scoped Classical in ∑ H : Normals G, Nat.card H

theorem cyclic_sum (G : Type*) [Group G] [Fintype G] [IsCyclic G] :
    normalSum G = ∑ d ∈ (Fintype.card G).divisors, d := by
  classical
  let n := Fintype.card G
  let f (H : Normals G) : ↥n.divisors :=
    ⟨Nat.card H, Nat.mem_divisors.mpr
      ⟨by simpa [n, Nat.card_eq_fintype_card (α := G)] using H.1.card_subgroup_dvd_card, Fintype.card_ne_zero⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · intro H K h
      exact Subtype.ext ((IsCyclic.subgroup_eq_iff_card_eq).2 (congrArg Subtype.val h))
    · intro d
      obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp (inferInstance : IsCyclic G)
      rw [Nat.card_eq_fintype_card] at hg
      have hd : d.val ∣ orderOf g := hg ▸ (Nat.mem_divisors.mp d.property).1
      let H := Subgroup.zpowers (g ^ (orderOf g / d.val))
      refine ⟨⟨H, inferInstance⟩, Subtype.ext ?_⟩
      exact (Nat.card_zpowers _).trans (orderOf_pow_orderOf_div (by rw [hg]; exact Fintype.card_ne_zero) hd)
  calc
    normalSum G = ∑ d : ↥n.divisors, d.val := bij.sum_comp Subtype.val
    _ = _ := Finset.sum_coe_sort n.divisors id

theorem cyclic_iff_perfect (G : Type*) [Group G] [Fintype G] [IsCyclic G] :
    IsLeinster G ↔ Nat.Perfect (Fintype.card G) := by
  change normalSum G = _ ↔ _
  rw [cyclic_sum, Nat.perfect_iff_sum_divisors_eq_two_mul Fintype.card_pos]

/-- A Leinster group has an element lying in no proper normal subgroup. -/
theorem exists_normal_generator {G : Type*} [Group G] [Fintype G] (h : IsLeinster G) :
    ∃ x : G, ∀ H : Subgroup G, H.Normal → x ∈ H → H = ⊤ := by
  classical
  let P := {H : Normals G // H ≠ whole G}
  let X := (H : P) × ↥H.val.val
  let f : X → G := fun t => t.2.val
  change (∑ H : Normals G, Nat.card H) = _ at h
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (whole G)] at h
  have topCard : Nat.card (whole G).val = Fintype.card G := by
    rw [whole, Subgroup.card_top, Nat.card_eq_fintype_card]
  have hc : Fintype.card X = Fintype.card G := by
    change Fintype.card ((H : P) × ↥H.val.val) = _
    rw [Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card]
    rw [Nat.card_eq_fintype_card (α := G)]
    change Nat.card (whole G).val + (∑ H : P, Nat.card H.val.val) = _ at h
    omega
  by_contra! hall
  have hf : Function.Surjective f := by
    intro x
    obtain ⟨H, hn, hx, hp⟩ := hall x
    exact ⟨⟨⟨⟨H, hn⟩, fun e => hp (congrArg Subtype.val e)⟩, ⟨x, hx⟩⟩, rfl⟩
  have hinj := ((Fintype.bijective_iff_surjective_and_card f).2 ⟨hf, hc⟩).1
  obtain ⟨⟨H, y⟩, _⟩ := hf 1
  have heq (K : P) : K = H := congrArg Sigma.fst
    (hinj (show f ⟨K, 1⟩ = f ⟨H, 1⟩ from rfl))
  apply H.property
  apply Subtype.ext
  apply (Subgroup.eq_top_iff' _).2
  intro x
  obtain ⟨⟨K, z⟩, hz⟩ := hf x
  have eqKH := heq K
  cases eqKH
  exact hz ▸ z.property

theorem cyclic_image {G A : Type*} [Group G] [Fintype G] [Group A] [IsMulCommutative A]
    (h : IsLeinster G) (f : G →* A) (hf : Function.Surjective f) : IsCyclic A := by
  obtain ⟨x, hx⟩ := exists_normal_generator h
  apply isCyclic_iff_exists_zpowers_eq_top.mpr
  refine ⟨f x, Subgroup.comap_injective hf ?_⟩
  rw [Subgroup.comap_top]
  apply hx ((Subgroup.zpowers (f x)).comap f) inferInstance
  exact Subgroup.mem_zpowers _

end LeinsterGroup
