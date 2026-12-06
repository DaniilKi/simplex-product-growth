import S08.Check

/-!
# Theorem 3, case 2 <= n <= 99: the table checks

`tabsOK` states that every literal table in `tabsFin` passes the finite check `tabCheck` (the hypothesis of `table_sound`);
it is evaluated by the kernel (`decide +kernel`, no `native_decide`).
-/

namespace S08

def tabFor (F : List ℕ) : Option (ℕ × List ℚ) :=
  (tabsFin.find? fun e => e.1 == F).map fun e => (e.2.1, e.2.2)

def tabsOK : Bool := tabsFin.all fun e => tabCheck e.1 e.2.1 e.2.2

theorem tabsOK_true : tabsOK = true := by decide +kernel

theorem tabFor_sound {F : List ℕ} {M : ℕ} {tab : List ℚ} (h : tabFor F = some (M, tab)) : TabOK F M tab := by
  unfold tabFor at h
  cases hf : tabsFin.find? (fun e => e.1 == F) with
  | none => simp [hf] at h
  | some e =>
    simp only [hf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    have hmem := List.mem_of_find?_eq_some hf
    have hp := List.find?_some hf
    have hc := List.all_eq_true.1 tabsOK_true e hmem
    have hF : e.1 = F := by simpa using hp
    obtain ⟨h1, h2⟩ := h
    have := tabOK_of_check hc
    rw [hF, h1, h2] at this
    exact this

end S08

#print axioms S08.tabFor_sound
