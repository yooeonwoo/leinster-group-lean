module

public import LeinsterGroup.Example

@[expose] public section

namespace LeinsterGroup

theorem cyclic_of_perfect_is_leinster (G : Type*) [Group G] [Fintype G]
    [IsCyclic G] (h_perfect : Nat.Perfect (Fintype.card G)) :
    IsLeinster G := by
  exact (cyclic_iff_perfect G).2 h_perfect

theorem abelian_is_leinster_iff_cyclic_perfect (G : Type*) [CommGroup G] [Fintype G] :
    IsLeinster G ↔ IsCyclic G ∧ Nat.Perfect (Fintype.card G) := by
  constructor
  · intro h
    have hc := cyclic_image h (MonoidHom.id G) Function.surjective_id
    exact ⟨hc, (cyclic_iff_perfect G).1 h⟩
  · rintro ⟨hc, hp⟩
    exact cyclic_of_perfect_is_leinster G hp

theorem exists_nonabelian_leinster_group :
    ∃ G : Type, ∃ (_ : Group G) (_ : Fintype G),
      IsLeinster G ∧ ¬ ∀ (a b : G), a * b = b * a := by
  exact ⟨DihedralGroup 3 × Multiplicative (ZMod 5), inferInstance, inferInstance, nonabelian_example⟩

theorem dihedral_is_leinster_iff_odd_perfect (n : ℕ) [NeZero n] :
    IsLeinster (DihedralGroup n) ↔ Nat.Perfect n ∧ Odd n := by
  have classify (ho : Odd n) : IsLeinster (DihedralGroup n) ↔ Nat.Perfect n := by
    change normalSum (DihedralGroup n) = _ ↔ _
    rw [odd_dihedral_sum n ho, DihedralGroup.card, Nat.perfect_iff_sum_divisors_eq_two_mul (NeZero.pos n)]
    omega
  exact ⟨fun h => let ho := dihedral_odd_of_leinster h; ⟨(classify ho).1 h, ho⟩,
    fun ⟨hp, ho⟩ => (classify ho).2 hp⟩

end LeinsterGroup
