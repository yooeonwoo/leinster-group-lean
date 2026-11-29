module

public import LeinsterGroup.Dihedral

@[expose] public section

namespace LeinsterGroup

private abbrev A := DihedralGroup 3
private abbrev B := Multiplicative (ZMod 5)

private theorem cardA : Fintype.card A = 6 := DihedralGroup.card
private theorem cardB : Fintype.card B = 5 := by simp [B]

/-- The sixth power of a pair retains precisely its second coordinate. -/
private theorem split_mem (K : Subgroup (A × B)) (a : A) (b : B) :
    (a,b) ∈ K ↔ (a,1) ∈ K ∧ (1,b) ∈ K := by
  have ha : a ^ 6 = 1 := by rw [← cardA]; exact pow_card_eq_one
  have hb : b ^ 5 = 1 := by simpa only [cardB] using (pow_card_eq_one (x := b))
  constructor
  · intro h
    have h₂ : (1,b) ∈ K := by
      simpa only [Prod.pow_mk, ha, show b^6 = b by rw [show 6 = 5+1 by decide, pow_succ, hb, one_mul]]
        using K.pow_mem h 6
    exact ⟨by simpa using K.div_mem h h₂, h₂⟩
  · rintro ⟨h₁,h₂⟩
    simpa using K.mul_mem h₁ h₂

private theorem example_sum : normalSum (A × B) = normalSum A * normalSum B := by
  classical
  let pair (p : Normals A × Normals B) : Normals (A × B) :=
    ⟨p.1.val.prod p.2.val, @Subgroup.prod_normal _ _ _ _ _ _ p.1.property p.2.property⟩
  have bij : Function.Bijective pair := by
    constructor
    · rintro ⟨H,K⟩ ⟨H',K'⟩ h
      have eqp : H.val.prod K.val = H'.val.prod K'.val := congrArg Subtype.val h
      apply Prod.ext <;> apply Subtype.ext <;> ext x
      · simpa [Subgroup.mem_prod] using (congrArg (fun L : Subgroup (A × B) => (x,1) ∈ L) eqp).to_iff
      · simpa [Subgroup.mem_prod] using (congrArg (fun L : Subgroup (A × B) => (1,x) ∈ L) eqp).to_iff
    · intro K
      let _ := K.property
      refine ⟨(⟨K.val.comap (MonoidHom.inl A B), inferInstance⟩,
                ⟨K.val.comap (MonoidHom.inr A B), inferInstance⟩), Subtype.ext ?_⟩
      ext ⟨a,b⟩
      exact (split_mem K.val a b).symm
  change (∑ K : Normals (A × B), Nat.card K.val) = _
  rw [← bij.sum_comp]
  calc
    _ = ∑ p : Normals A × Normals B, Nat.card p.1.val * Nat.card p.2.val := by
      apply Finset.sum_congr rfl
      intro p _
      exact (Nat.card_congr (p.1.val.prodEquiv p.2.val).toEquiv).trans (Nat.card_prod _ _)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold normalSum
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]

theorem nonabelian_example : IsLeinster (DihedralGroup 3 × Multiplicative (ZMod 5)) ∧
    ¬ ∀ a b : DihedralGroup 3 × Multiplicative (ZMod 5), a*b = b*a := by
  constructor
  · change normalSum (A × B) = _
    rw [example_sum, odd_dihedral_sum 3 (by decide), cyclic_sum, cardB, Fintype.card_prod, cardA, cardB]
    decide
  · intro h
    apply DihedralGroup.not_commutative (by decide : 3 ≠ 1) (by decide : 3 ≠ 2)
    exact ⟨⟨fun a b => congrArg Prod.fst (h (a,1) (b,1))⟩⟩

end LeinsterGroup
