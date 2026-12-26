/-
Copyright 2026 The Formal Conjectures Authors.
Definitions, target statements and density table from Formal Conjectures, files 246
and 1110, revision dcfa7ca3db5d975578c930a07ceb4fe03eaa857f, Apache 2.0.
Repackaged in a fresh namespace. Proofs below reduce the targets to the work of
Ben Cresswell in Solution.lean and Companion.lean. See NOTICE and README.md.
-/
import Companion

namespace FC1110

namespace Erdos246

def Gamma (a b : ℕ) : Set ℕ :=
  {x | ∃ k l : ℕ, x = a ^ k * b ^ l}

end Erdos246

namespace Erdos1110

open Filter Topology

def Representable (p q n : ℕ) : Prop :=
  ∃ s : Finset ℕ,
    (s : Set ℕ) ⊆ Erdos246.Gamma p q ∧
    IsAntichain (· ∣ ·) (s : Set ℕ) ∧
    s.sum id = n

noncomputable def erdos_1110.parts.i.answer (p q : ℕ) : ℝ :=
  match p, q with
  | 3, 2 | 5, 2 | 5, 3 => 0
  | 7, 2 => 1 / 2
  | 9, 2 => 1 / 4
  | 4, 3 => 2 / 3
  | _, _ => 1

theorem complementary_table (p q : ℕ) (hpq : q < p) :
    erdos_1110.parts.i.answer p q = 1 - _root_.Erdos1110.densityValue p q := by
  unfold _root_.Erdos1110.densityValue
  rw [min_eq_right hpq.le, max_eq_left hpq.le]
  unfold _root_.Erdos1110.orderedDensity erdos_1110.parts.i.answer
  split <;> norm_num
  split_ifs <;> norm_num <;> subst_vars <;> simp_all

-- Preserve the exact FC binder hne. Cresswell proves more, including the excluded pair.
set_option linter.unusedVariables false in
open scoped Classical in
theorem erdos_1110.parts.i (p q : ℕ) (hpq : q < p) (hq : 2 ≤ q)
    (hc : Nat.Coprime p q) (hne : ¬(p = 3 ∧ q = 2)) :
    Tendsto (fun N : ℕ ↦
        (((Finset.Icc 1 N).filter fun n ↦ ¬Representable p q n).card : ℝ) / N)
      atTop (𝓝 (erdos_1110.parts.i.answer p q)) := by
  clear hne
  rw [complementary_table p q hpq]
  exact (ErdosLewin.densities p q (hq.trans hpq.le) hq hc).2

theorem erdos_1110.parts.ii :
    ∀ (p q : ℕ), q < p → 2 ≤ q →
      Nat.Coprime p q → ¬(p = 3 ∧ q = 2) →
      ∃ A : Set ℕ, A.Infinite ∧ A.Pairwise Nat.Coprime ∧
        ∀ n ∈ A, ¬Representable p q n := by
  exact _root_.Erdos1110.erdos_1110

end Erdos1110
end FC1110

#print axioms ErdosLewin.densities
#print axioms Erdos1110.erdos_1110
#print axioms ErdosLewin.full_problem
#print axioms FC1110.Erdos1110.complementary_table
#print axioms FC1110.Erdos1110.erdos_1110.parts.i
#print axioms FC1110.Erdos1110.erdos_1110.parts.ii
