module

public import LeinsterGroup.Counting

@[expose] public section

namespace LeinsterGroup

open DihedralGroup

private abbrev C (n : ℕ) := Multiplicative (ZMod n)

private def rot (n : ℕ) : C n →* DihedralGroup n where
  toFun a := r a.toAdd
  map_one' := r_zero
  map_mul' _ _ := rfl

private theorem rot_inj (n : ℕ) : Function.Injective (rot n) := fun _ _ h => r.inj h

private theorem rot_normal {n : ℕ} (H : Subgroup (C n)) : (H.map (rot n)).Normal := by
  constructor
  rintro _ ⟨a, ha, rfl⟩ (j | j)
  · refine ⟨a, ha, ?_⟩
    change r _ = r j * r a.toAdd * (r j)⁻¹
    simp
  · refine ⟨a⁻¹, H.inv_mem ha, ?_⟩
    change r (-a.toAdd) = sr j * r a.toAdd * (sr j)⁻¹
    simp

private theorem rot_proper {n : ℕ} (H : Subgroup (C n)) : H.map (rot n) ≠ ⊤ := by
  intro e
  have h : sr (0 : ZMod n) ∈ H.map (rot n) := e ▸ Subgroup.mem_top _
  obtain ⟨a, _, ha⟩ := h
  contradiction

private theorem top_of_reflection {n : ℕ} [NeZero n] (hn : Odd n)
    (H : Subgroup (DihedralGroup n)) (hnorm : H.Normal) {a : ZMod n} (ha : sr a ∈ H) :
    H = ⊤ := by
  let double := fun x : ZMod n => x + x
  have hinj : Function.Injective double := by
    intro x y h
    change x + x = y + y at h
    exact sub_eq_zero.mp ((ZMod.add_self_eq_zero_iff_eq_zero hn).1 (show (x-y)+(x-y)=0 by grind))
  have all_sr (b : ZMod n) : sr b ∈ H := by
    obtain ⟨j, hj⟩ := (Finite.injective_iff_surjective.mp hinj) (a-b)
    have h := hnorm.conj_mem _ ha (r j)
    change j + j = a-b at hj
    simpa only [r_mul_sr, inv_r, sr_mul_r, show a-j + -j = b by grind] using h
  apply (Subgroup.eq_top_iff' _).2
  rintro (b | b)
  · simpa using H.mul_mem (all_sr 0) (all_sr b)
  · exact all_sr b

theorem odd_dihedral_sum (n : ℕ) [NeZero n] (hn : Odd n) :
    normalSum (DihedralGroup n) = 2*n + ∑ d ∈ n.divisors, d := by
  classical
  let P := {H : Normals (DihedralGroup n) // H ≠ whole _}
  let lift (H : Normals (C n)) : P :=
    ⟨⟨H.val.map (rot n), rot_normal H.val⟩, fun e => rot_proper _ (congrArg Subtype.val e)⟩
  have bij : Function.Bijective lift := by
    constructor
    · intro H K h
      exact Subtype.ext (Subgroup.map_injective (rot_inj n) (congrArg (fun t : P => t.val.val) h))
    · intro K
      let H := K.val.val.comap (rot n)
      refine ⟨⟨H, inferInstance⟩, Subtype.ext (Subtype.ext ?_)⟩
      apply le_antisymm (Subgroup.map_comap_le _ _)
      rintro (a | a) ha
      · exact ⟨Multiplicative.ofAdd a, ha, rfl⟩
      · exact False.elim (K.property (Subtype.ext (top_of_reflection hn _ K.val.property ha)))
  change (∑ H : Normals (DihedralGroup n), Nat.card H.val) = _
  rw [Fintype.sum_eq_add_sum_subtype_ne _ (whole _)]
  change Nat.card (⊤ : Subgroup (DihedralGroup n)) + (∑ K : P, Nat.card K.val.val) = _
  rw [Subgroup.card_top, DihedralGroup.nat_card]
  congr 1
  rw [← bij.sum_comp (fun K : P => Nat.card K.val.val)]
  change (∑ H : Normals (C n), Nat.card (H.val.map (rot n))) = _
  simp_rw [Subgroup.card_map_of_injective (rot_inj n)]
  have hc : Fintype.card (C n) = n := by simp [C]
  simpa only [normalSum, hc] using cyclic_sum (C n)

private def reduceTwo {n : ℕ} (h : 2 ∣ n) : DihedralGroup n →* DihedralGroup 2 where
  toFun
    | r i => r (ZMod.castHom h (ZMod 2) i)
    | sr i => sr (ZMod.castHom h (ZMod 2) i)
  map_one' := by change r ((ZMod.castHom h (ZMod 2)) 0) = r 0; rw [map_zero]
  map_mul' := by rintro (a | a) (b | b) <;> simp only [r_mul_r, r_mul_sr, sr_mul_r, sr_mul_sr, map_add, map_sub]

theorem dihedral_odd_of_leinster {n : ℕ} [NeZero n] (h : IsLeinster (DihedralGroup n)) :
    Odd n := by
  by_contra he
  have hd := (Nat.not_odd_iff_even.mp he).two_dvd
  have hf : Function.Surjective (reduceTwo hd) := by
    rintro (i | i) <;> obtain ⟨j, rfl⟩ := ZMod.castHom_surjective hd i
    · exact ⟨r j, rfl⟩
    · exact ⟨sr j, rfl⟩
  let _ : IsMulCommutative (DihedralGroup 2) := DihedralGroup.commutative_iff.mpr (Or.inr rfl)
  exact DihedralGroup.not_isCyclic (by decide : 2 ≠ 1) (cyclic_image h _ hf)

end LeinsterGroup
