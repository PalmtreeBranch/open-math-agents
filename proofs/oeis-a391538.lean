import OMAStatements.S_oeis_a391538

-- Proof by Herman Palmgren (@PalmtreeBranch), using Codex.

open OMA.S_oeis_a391538

namespace BasketProof

private abbrev weight (s : Finset ℕ) : ℕ := ∑ c ∈ s, c

private theorem respond {t : ℕ} {coins : Finset ℕ} {s : Fin 3 → ℕ}
    (h : ∀ i, ∃ c ∈ coins, CanForce t (coins.erase c) (Function.update s i (s i + c))) :
    CanForce t coins s := by
  choose choice legal next using h
  exact .turn choice legal next

/-- Six consecutive coins split into three pairs of equal weight. -/
private def extend (m : ℕ) (g : Fin 3 → Finset ℕ) (i : Fin 3) : Finset ℕ :=
  insert (m + 1 + i.val) (insert (m + 6 - i.val) (g i))

private def Balanced (m : ℕ) (g : Fin 3 → Finset ℕ) : Prop :=
  (∀ i, g i ⊆ Finset.Icc 1 m) ∧
  (∀ i j, i ≠ j → Disjoint (g i) (g j)) ∧
  (∀ i, (m + 1) * m / 6 ≤ weight (g i))

private theorem extend_balanced {m : ℕ} {g : Fin 3 → Finset ℕ}
    (h : Balanced m g) : Balanced (m + 6) (extend m g) := by
  obtain ⟨hin, hdis, hweight⟩ := h
  have hbound {i : Fin 3} {c : ℕ} (hc : c ∈ g i) := (Finset.mem_Icc.mp (hin i hc)).2
  refine ⟨?_, ?_, ?_⟩
  · intro i c hc
    have hi := i.isLt
    simp only [extend, Finset.mem_insert] at hc
    rcases hc with rfl | rfl | hc
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hin i hc)).1, by have := hbound hc; omega⟩
  · intro i j hij
    apply Finset.disjoint_left.mpr
    intro c hc hd
    have hi := i.isLt
    have hj := j.isLt
    have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
    simp only [extend, Finset.mem_insert] at hc hd
    rcases hc with hc | hc | hc <;> rcases hd with hd | hd | hd
    all_goals first
      | exact Finset.disjoint_left.mp (hdis i j hij) hc hd
      | have := hbound hc; omega
      | have := hbound hd; omega
      | omega
  · intro i
    have hi := i.isLt
    have ha : m + 1 + i.val ∉ g i := fun hc => by have := hbound hc; omega
    have hb : m + 6 - i.val ∉ g i := fun hc => by have := hbound hc; omega
    have hab : m + 1 + i.val ≠ m + 6 - i.val := by omega
    have hw := hweight i
    have he : (m + 6 + 1) * (m + 6) = (m + 1) * m + 6 * (2 * m + 7) := by ring
    simp [extend, weight, ha, hb, hab, he] at hw ⊢
    omega

private theorem balanced_all (m : ℕ) (hm : 4 ≤ m) : ∃ g, Balanced m g := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hsmall : m < 10
    · interval_cases m
      · exact ⟨![{1, 2}, {3}, {4}], by unfold Balanced; decide⟩
      · exact ⟨![{1, 4}, {2, 3}, {5}], by unfold Balanced; decide⟩
      · exact ⟨![{1, 6}, {2, 5}, {3, 4}], by unfold Balanced; decide⟩
      · exact ⟨![{1, 2, 6}, {3, 7}, {4, 5}], by unfold Balanced; decide⟩
      · exact ⟨![{1, 2, 3, 6}, {4, 8}, {5, 7}], by unfold Balanced; decide⟩
      · exact ⟨![{1, 2, 3, 4, 5}, {6, 9}, {7, 8}], by unfold Balanced; decide⟩
    · obtain ⟨g, hg⟩ := ih (m - 6) (by omega) (by omega)
      have he : m - 6 + 6 = m := by omega
      exact ⟨extend (m - 6) g, he ▸ extend_balanced hg⟩

/-- Reaching the target early suffices because basket totals only increase. -/
private theorem reached {t : ℕ} (coins : Finset ℕ) (s : Fin 3 → ℕ)
    (hs : ∃ j, t ≤ s j) : CanForce t coins s := by
  induction coins using Finset.strongInductionOn generalizing s with
  | _ coins ih =>
    rcases coins.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · exact .finish hs
    · refine respond (fun i => ⟨c, hc, ih _ (Finset.erase_ssubset hc) _ ?_⟩)
      obtain ⟨j, hj⟩ := hs
      refine ⟨j, ?_⟩
      by_cases h : j = i
      · subst j; simpa using (show t ≤ s i + c by omega)
      · simpa [Function.update_of_ne h] using hj

/-- Keep the largest coin in reserve. Exhausting a basket's assigned group
lets the player place the reserve in that basket and reach the target. -/
private theorem play_groups {t n : ℕ} (coins : Finset ℕ) (s : Fin 3 → ℕ)
    (g : Fin 3 → Finset ℕ) (hn : n ∈ coins) (hin : ∀ i, g i ⊆ coins)
    (hreserve : ∀ i, n ∉ g i) (hdis : ∀ i j, i ≠ j → Disjoint (g i) (g j))
    (hw : ∀ i, t ≤ s i + weight (g i) + n) : CanForce t coins s := by
  induction coins using Finset.strongInductionOn generalizing s g with
  | _ coins ih =>
    refine respond (fun i => ?_)
    rcases (g i).eq_empty_or_nonempty with hzero | ⟨c, hc⟩
    · refine ⟨n, hn, reached _ _ ⟨i, ?_⟩⟩
      simpa [hzero, weight] using hw i
    · have hcoins := hin i hc
      have hn' : n ∈ coins.erase c := Finset.mem_erase.mpr ⟨fun he => hreserve i (he ▸ hc), hn⟩
      refine ⟨c, hcoins, ih _ (Finset.erase_ssubset hcoins) _
        (fun j => (g j).erase c) hn' ?_ ?_ ?_ ?_⟩
      · intro j x hx
        exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hin j (Finset.mem_erase.mp hx).2⟩
      · intro j hj
        exact hreserve j (Finset.mem_erase.mp hj).2
      · intro j k hjk
        exact (hdis j k hjk).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _)
      · intro j
        by_cases hji : j = i
        · subst j
          have hsum := (g i).sum_erase_add (fun x => x) hc
          have hi := hw i
          simp [weight] at hi ⊢
          omega
        · have hnot : c ∉ g j := fun hx => Finset.disjoint_left.mp (hdis i j (Ne.symm hji)) hc hx
          simpa [Function.update_of_ne hji, Finset.erase_eq_of_notMem hnot] using hw j

/-- Presenting a least-loaded basket bounds each new score by a third of
the total value of all coins plus two thirds of the largest coin. -/
private theorem upper {t n total : ℕ} (coins : Finset ℕ) (s : Fin 3 → ℕ)
    (win : CanForce t coins s) (hcoin : ∀ c ∈ coins, c ≤ n)
    (hsum : weight coins + ∑ i, s i = total)
    (hcap : ∀ i, 3 * s i ≤ total + 2 * n) : 3 * t ≤ total + 2 * n := by
  induction coins using Finset.strongInductionOn generalizing s with
  | _ coins ih =>
    cases win with
    | finish h =>
      obtain ⟨i, hi⟩ := h
      have := hcap i
      omega
    | turn choice legal play =>
      obtain ⟨i, _, hmin⟩ := Finset.univ.exists_min_image s Finset.univ_nonempty
      let c := choice i
      have hc : c ∈ coins := legal i
      have won : CanForce t (coins.erase c) (Function.update s i (s i + c)) := play i
      have hmin' : 3 * s i ≤ ∑ j, s j := by
        simpa [Nat.mul_comm] using
          (Finset.sum_le_sum (s := Finset.univ) (fun j hj => hmin j hj))
      have herase := coins.sum_erase_add (fun x => x) hc
      have hupdate : (∑ j, Function.update s i (s i + c) j) = (∑ j, s j) + c := by
        rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
        have hbefore := Finset.univ.add_sum_erase s (Finset.mem_univ i)
        omega
      refine ih _ (Finset.erase_ssubset hc) _ won
        (fun x hx => hcoin x (Finset.mem_erase.mp hx).2) ?_ ?_
      · rw [hupdate]
        simp only [weight] at hsum ⊢
        omega
      · intro j
        by_cases hji : j = i
        · subst j
          have hcn := hcoin c hc
          simp only [weight] at hsum
          simp only [Function.update_self]
          omega
        · simpa [Function.update_of_ne hji] using hcap j

private theorem two_weight (n : ℕ) : 2 * weight (Finset.Icc 1 n) = n * (n + 1) := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    have h : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext v
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hn : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [h, weight, Finset.sum_insert hn]
    simp only [weight] at ih
    nlinarith

theorem value : ∀ n : ℕ, 4 < n →
    IsGreatest {t : ℕ | CanForce t (Finset.Icc 1 n) (fun _ => 0)}
      (n + n * (n - 1) / 6) := by
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨g, hin, hdis, hweight⟩ := balanced_all m (by omega)
  constructor
  · apply play_groups (n := m + 1) (g := g)
    · simp
    · intro i x hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hin i hx)).1, by
        have := (Finset.mem_Icc.mp (hin i hx)).2; omega⟩
    · intro i hx
      have := (Finset.mem_Icc.mp (hin i hx)).2
      omega
    · exact hdis
    · intro i
      have := hweight i
      simpa [Nat.add_comm] using (Nat.add_le_add_right this (m + 1))
  · intro t ht
    have hup := upper (t := t) (n := m + 1) (total := weight (Finset.Icc 1 (m + 1)))
      (Finset.Icc 1 (m + 1)) (fun _ => 0) ht (fun _ hc => (Finset.mem_Icc.mp hc).2)
      (by simp) (by simp)
    have hdouble : 2 * weight (Finset.Icc 1 (m + 1)) = (m + 1) * m + 2 * (m + 1) := by
      rw [two_weight]; ring
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel] at *
    omega

end BasketProof

theorem OMA.solution : type_of% @OMA.S_oeis_a391538.main := BasketProof.value
