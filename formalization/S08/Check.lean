import S08.Tabs

/-!
# Kernel checks of the finite parts of Theorem 3

`tabCheck` is a Boolean version of `TabOK`; `decide +kernel` evaluates it (no `native_decide`).
-/

namespace S08

def tabCheck (F : List ℕ) (M : ℕ) (tab : List ℚ) : Bool :=
  decide (1 ≤ tab.getD 0 0) &&
  (List.range (M + 1)).all fun m => (List.range (m + 1)).all fun d =>
    decide (d = 0) || F.contains d || decide (cc d * tab.getD (m - d) 0 ≤ tab.getD m 0)

theorem tabOK_of_check {F : List ℕ} {M : ℕ} {tab : List ℚ} (h : tabCheck F M tab = true) : TabOK F M tab := by
  unfold tabCheck at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    List.contains_iff_mem] at h
  obtain ⟨h0, h1⟩ := h
  refine ⟨h0, ?_⟩
  intro m hm d hd hd1 hdF
  have := h1 m hm d hd
  rcases this with (h | h) | h
  · omega
  · exact absurd h hdF
  · exact h

theorem tab12_chk : tabCheck [12] 48 tab12 = true := by decide +kernel

end S08
