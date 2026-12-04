/-
Copyright 2026 The Erdos1101 Lean Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Erdos1101.ChebyshevPrimes
public import Erdos1101.ConditionalExpectation
public import Erdos1101.Defs
public import Erdos1101.GapBound
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Proof of Erdős Problem #1101, Part 2

This module combines:
1. The Chebyshev block prime pools and block configuration space (`Erdos1101.ChebyshevPrimes`),
2. The uniform conditional gap probability tail bound (`Erdos1101.GapBound`), and
3. The finite-dependency Method of Conditional Expectations (`Erdos1101.ConditionalExpectation`),

to construct a deterministic good sequence `u : ℕ → ℕ` with sub-exponential growth
`(fun n => Real.log (u n : ℝ)) =o[atTop] (fun n => (n : ℝ))`, proving
`Erdos1101.erdos_1101.parts.ii`.
-/

@[expose] public section

open Nat Filter Asymptotics

namespace Erdos1101

/-! ### Active bad-event family and global union bound -/

/-- Threshold `t₀(m)` extracted from `exists_condProb_BadEvent_le m`. -/
noncomputable def tZero (m : ℕ) : ℕ :=
  (exists_condProb_BadEvent_le m).choose

lemma tZero_ge_add_three (m : ℕ) : m + 3 ≤ tZero m :=
  (exists_condProb_BadEvent_le m).choose_spec.1

lemma tZero_ge_ten_mul (m : ℕ) : 10 * (m + 1) ≤ tZero m :=
  (exists_condProb_BadEvent_le m).choose_spec.2.1

lemma tZero_uncovered_ge (m t : ℕ) (ht : tZero m ≤ t)
    (pref : Prefix BlockChoice (bCut t)) (y : ℕ) :
    Rtarget m t ≤ (uncoveredSet m t pref y).card :=
  (exists_condProb_BadEvent_le m).choose_spec.2.2.1 t ht pref y

lemma tZero_condProb_le (m t : ℕ) (ht : tZero m ≤ t)
    (pref : Prefix BlockChoice (bCut t)) :
    condProb (bMax t) (BadEvent m t) (bCut t) pref ≤ (2 : ℝ) ^ (-(t : ℤ)) :=
  (exists_condProb_BadEvent_le m).choose_spec.2.2.2 t ht pref

/-- Active bad event indexed by `(m, t) : ℕ × ℕ`, firing only when `tZero m ≤ t`. -/
def activeBadEvent (e : ℕ × ℕ) (full : Prefix BlockChoice (bMax e.2)) : Prop :=
  tZero e.1 ≤ e.2 ∧ BadEvent e.1 e.2 full

noncomputable instance instDecidablePredActiveBadEvent (e : ℕ × ℕ) :
    DecidablePred (activeBadEvent e) :=
  Classical.decPred _

private lemma condProb_activeBadEvent_le (e : ℕ × ℕ) :
    condProb (bMax e.2) (activeBadEvent e) 0 emptyPrefix ≤
    if tZero e.1 ≤ e.2 then (1 / 2 : ℝ) ^ e.2 else 0 := by
  rcases e with ⟨m, t⟩
  by_cases ht : tZero m ≤ t
  · simp only [ht, ↓reduceIte]
    refine condProb_zero_le_of_prefix_bound (bMax t) (activeBadEvent (m, t)) (bCut t)
      ((1 / 2 : ℝ) ^ t) fun pref => ?_
    have hEq : condProb (bMax t) (activeBadEvent (m, t)) (bCut t) pref =
        condProb (bMax t) (BadEvent m t) (bCut t) pref := by
      unfold condProb
      have hle : bCut t ≤ bMax t := bCut_le_bMax t
      rw [dite_eq_left_of_eq_true (eq_true hle), dite_eq_left_of_eq_true (eq_true hle)]
      have hfilt :
          (Finset.univ.filter fun ext : ∀ b : Fin (bMax t - bCut t), BlockChoice (bCut t + b.1) =>
            activeBadEvent (m, t) (appendPrefix hle pref ext)) =
          (Finset.univ.filter fun ext : ∀ b : Fin (bMax t - bCut t), BlockChoice (bCut t + b.1) =>
            BadEvent m t (appendPrefix hle pref ext)) := by
        ext ext
        simp [activeBadEvent, ht]
      rw [hfilt]
    rw [hEq]
    have hpow : (2 : ℝ) ^ (-(t : ℤ)) = (1 / 2 : ℝ) ^ t := by
      rw [zpow_neg, zpow_natCast, one_div, inv_pow]
    rw [← hpow]
    exact tZero_condProb_le m t ht pref
  · simp only [ht, ↓reduceIte]
    rw [condProb_eq_zero_of_false (bMax t) (activeBadEvent (m, t))
      (fun full h => ht h.1)]

private lemma summable_tail_geom (N : ℕ) :
    Summable fun t : ℕ => if N ≤ t then (1 / 2 : ℝ) ^ t else 0 := by
  refine summable_geometric_two.of_nonneg_of_le (fun t => by split_ifs <;> positivity) fun t => ?_
  split_ifs
  · exact le_rfl
  · positivity

private lemma tsum_tail_geom (N : ℕ) :
    ∑' t : ℕ, (if N ≤ t then (1 / 2 : ℝ) ^ t else 0) = (1 / 2 : ℝ) ^ N * 2 := by
  have hshift :
      ∑' t : ℕ, (if N ≤ t then (1 / 2 : ℝ) ^ t else 0) =
      ∑' k : ℕ, (1 / 2 : ℝ) ^ (N + k) := by
    have h1 := (summable_tail_geom N).sum_add_tsum_nat_add N
    have hfin : ∑ t ∈ Finset.range N, (if N ≤ t then (1 / 2 : ℝ) ^ t else 0) = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      rw [Finset.mem_range] at ht
      simp [show ¬ N ≤ t by omega]
    rw [hfin, zero_add] at h1
    rw [← h1]
    refine tsum_congr fun k => ?_
    simp [Nat.add_comm]
  rw [hshift]
  have hmul : (fun k : ℕ => (1 / 2 : ℝ) ^ (N + k)) =
      fun k : ℕ => (1 / 2 : ℝ) ^ N * (1 / 2 : ℝ) ^ k := by
    funext k; exact pow_add _ _ _
  rw [hmul, tsum_mul_left, tsum_geometric_two]

/-- Existence of a deterministic block configuration avoiding every active bad event `BadEvent m t`
for all `m : ℕ` and all `t ≥ tZero m`. -/
theorem exists_good_config :
    ∃ U : ∀ b : ℕ, BlockChoice b,
      ∀ m t : ℕ, tZero m ≤ t → ¬ BadEvent m t (fullRestrict U (bMax t)) := by
  let g : ℕ × ℕ → ℝ := fun e => if tZero e.1 ≤ e.2 then (1 / 2 : ℝ) ^ e.2 else 0
  have hg_nonneg : ∀ e : ℕ × ℕ, 0 ≤ g e := fun e => by
    dsimp only [g]; split_ifs <;> positivity
  have hg_row_sum : ∀ m : ℕ, ∑' t : ℕ, g (m, t) ≤ (1 / 2 : ℝ) ^ (m + 2) := by
    intro m
    dsimp only [g]
    rw [tsum_tail_geom (tZero m)]
    have hm3 : m + 3 ≤ tZero m := tZero_ge_add_three m
    have hpow : (1 / 2 : ℝ) ^ tZero m ≤ (1 / 2 : ℝ) ^ (m + 3) :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hm3
    have heq : (1 / 2 : ℝ) ^ (m + 3) * 2 = (1 / 2 : ℝ) ^ (m + 2) := by
      rw [show m + 3 = (m + 2) + 1 by omega, pow_succ]
      ring
    linarith
  have hg_row_summ : Summable fun m : ℕ => ∑' t : ℕ, g (m, t) := by
    have hgeom : Summable fun m : ℕ => (1 / 2 : ℝ) ^ (m + 2) := by
      simpa only [pow_add] using summable_geometric_two.mul_right ((1 / 2 : ℝ) ^ 2)
    exact hgeom.of_nonneg_of_le (fun m => tsum_nonneg fun t => hg_nonneg (m, t)) hg_row_sum
  have hg_summ : Summable g := by
    rw [summable_prod_of_nonneg hg_nonneg]
    exact ⟨fun m => summable_tail_geom (tZero m), hg_row_summ⟩
  have hg_tsum_le : ∑' e : ℕ × ℕ, g e ≤ 1 / 2 := by
    rw [hg_summ.tsum_prod' (fun m => summable_tail_geom (tZero m))]
    have hgeom : Summable fun m : ℕ => (1 / 2 : ℝ) ^ (m + 2) := by
      simpa only [pow_add] using summable_geometric_two.mul_right ((1 / 2 : ℝ) ^ 2)
    have hle : ∑' m : ℕ, ∑' t : ℕ, g (m, t) ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 2) :=
      hg_row_summ.tsum_le_tsum hg_row_sum hgeom
    have hval : ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + 2) = 1 / 2 := by
      have hmul : (fun m : ℕ => (1 / 2 : ℝ) ^ (m + 2)) =
          fun m : ℕ => (1 / 2 : ℝ) ^ 2 * (1 / 2 : ℝ) ^ m := by
        funext m; rw [pow_add, mul_comm]
      rw [hmul, tsum_mul_left, tsum_geometric_two]
      norm_num
    linarith
  have hprob_summ :
      Summable fun e : ℕ × ℕ => condProb (bMax e.2) (activeBadEvent e) 0 emptyPrefix :=
    hg_summ.of_nonneg_of_le (fun e => condProb_nonneg _ _ _ _) condProb_activeBadEvent_le
  have hprob_lt :
      ∑' e : ℕ × ℕ, condProb (bMax e.2) (activeBadEvent e) 0 emptyPrefix < 1 := by
    have hle :
        ∑' e : ℕ × ℕ, condProb (bMax e.2) (activeBadEvent e) 0 emptyPrefix ≤
        ∑' e : ℕ × ℕ, g e :=
      hprob_summ.tsum_le_tsum condProb_activeBadEvent_le hg_summ
    linarith
  obtain ⟨U, hU⟩ := exists_avoiding_all (α := BlockChoice) (ι := ℕ × ℕ)
    (fun e => bMax e.2) activeBadEvent hprob_summ hprob_lt
  exact ⟨U, fun m t ht hbad => hU (m, t) ⟨ht, hbad⟩⟩

/-! ### Verification of `IsGood (seqOf U)` and headline theorem -/

private lemma bddAbove_t_set (U : ∀ b : ℕ, BlockChoice b) (x : ℕ) :
    BddAbove { k : ℕ | ∏ i ∈ Finset.range k, seqOf U i ≤ x } := by
  refine ⟨x, fun k hk => ?_⟩
  simp only [Set.mem_ofPred_eq] at hk
  have h2 : 2 ^ k ≤ ∏ i ∈ Finset.range k, seqOf U i := by
    calc
      2 ^ k = ∏ _i ∈ Finset.range k, 2 := by simp
      _ ≤ ∏ i ∈ Finset.range k, seqOf U i :=
        Finset.prod_le_prod fun i _ => (seqOf_prime U i).two_le
  exact le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (le_trans h2 hk)

private lemma t_seqOf_lt_X (U : ∀ b : ℕ, BlockChoice b) (x : ℕ) :
    x < X (t (seqOf U) x) := by
  set tx := t (seqOf U) x
  have hnot_mem : tx + 1 ∉ { k : ℕ | ∏ i ∈ Finset.range k, seqOf U i ≤ x } := by
    intro hmem
    have hle : tx + 1 ≤ tx := le_csSup (bddAbove_t_set U x) hmem
    omega
  simp only [Set.mem_ofPred_eq, not_le] at hnot_mem
  have hprod_le : ∏ i ∈ Finset.range (tx + 1), seqOf U i ≤ X tx :=
    Finset.prod_le_prod fun i _ => le_of_lt (seqOf_lt_sixteen_mul_B U i)
  exact lt_of_lt_of_le hnot_mem hprod_le

private lemma le_t_seqOf_of_prod_le (U : ∀ b : ℕ, BlockChoice b) (k x : ℕ)
    (hx : ∏ i ∈ Finset.range k, (16 * B i) ≤ x) :
    k ≤ t (seqOf U) x := by
  have hmem : k ∈ { j : ℕ | ∏ i ∈ Finset.range j, seqOf U i ≤ x } := by
    simp only [Set.mem_ofPred_eq]
    refine le_trans ?_ hx
    exact Finset.prod_le_prod fun i _ => le_of_lt (seqOf_lt_sixteen_mul_B U i)
  exact le_csSup (bddAbove_t_set U x) hmem

/-- Any configuration `U` avoiding all active bad events yields a good sequence `seqOf U`. -/
theorem isGood_of_avoiding (U : ∀ b : ℕ, BlockChoice b)
    (havoid : ∀ m t : ℕ, tZero m ≤ t → ¬ BadEvent m t (fullRestrict U (bMax t))) :
    IsGood (seqOf U) := by
  classical
  refine ⟨seqOf_strictMono U, seqOf_coprime U, summable_one_div_seqOf U, ?_⟩
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  set X0 : ℕ := ∏ i ∈ Finset.range (tZero m), (16 * B i)
  filter_upwards [eventually_ge_atTop X0] with x hx
  intro k hk
  set tx := t (seqOf U) x
  have htx_ge : tZero m ≤ tx := le_t_seqOf_of_prod_le U (tZero m) x hx
  have htx_pos : 1 ≤ tx := by
    have := tZero_ge_add_three m
    omega
  have hx_lt_X : x < X tx := t_seqOf_lt_X U x
  set y := A (seqOf U) k
  have hy1 : 1 ≤ y := one_le_A_seqOf U k
  have hyX : y < X tx := lt_trans hk hx_lt_X
  have hnot : ¬ BadEvent m tx (fullRestrict U (bMax tx)) := havoid m tx htx_ge
  obtain ⟨z, hz_ASet, hzy1, hzyL⟩ := exists_ASet_of_not_BadEvent U m tx hnot hy1 hyX
  -- Show `A (seqOf U) (k + 1) ≤ z`
  have hinf := ASet_seqOf_infinite U
  have hcount : A (seqOf U) (Nat.count (fun a => a ∈ ASet (seqOf U)) z) = z :=
    Nat.nth_count hz_ASet
  have hk_lt_count : k < Nat.count (fun a => a ∈ ASet (seqOf U)) z := by
    have hlt_val : A (seqOf U) k < A (seqOf U) (Nat.count (fun a => a ∈ ASet (seqOf U)) z) := by
      rw [hcount]
      omega
    exact (Nat.nth_strictMono hinf).lt_iff_lt.mp hlt_val
  have hnext_le_z : A (seqOf U) (k + 1) ≤ z := by
    calc
      A (seqOf U) (k + 1)
          ≤ A (seqOf U) (Nat.count (fun a => a ∈ ASet (seqOf U)) z) :=
            (Nat.nth_strictMono hinf).monotone (Nat.succ_le_of_lt hk_lt_count)
      _ = z := hcount
  have hgap_nat : A (seqOf U) (k + 1) ≤ A (seqOf U) k + LPref m tx (fullRestrict U (bCut tx)) :=
    le_trans hnext_le_z hzyL
  have hgap_real :
      (A (seqOf U) (k + 1) : ℝ) - (A (seqOf U) k : ℝ) ≤
      (LPref m tx (fullRestrict U (bCut tx)) : ℝ) := by
    have hcast : (A (seqOf U) (k + 1) : ℝ) ≤
        (A (seqOf U) k : ℝ) + (LPref m tx (fullRestrict U (bCut tx)) : ℝ) := by
      exact_mod_cast hgap_nat
    linarith
  have hL_lt := LPref_lt_gap_bound U m tx htx_pos
  have hD_inv_pos : 0 < (∏' i : ℕ, (1 - 1 / (seqOf U i : ℝ)))⁻¹ :=
    inv_pos.mpr (tprod_seqOf_pos U)
  have htx_pos_r : (0 : ℝ) < (tx : ℝ) := by exact_mod_cast htx_pos
  have hmono_eps :
      (1 + 1 / (m + 1 : ℝ)) * (tx : ℝ) * (∏' i : ℕ, (1 - 1 / (seqOf U i : ℝ)))⁻¹ ≤
      (1 + ε) * (tx : ℝ) * (∏' i : ℕ, (1 - 1 / (seqOf U i : ℝ)))⁻¹ := by
    refine mul_le_mul_of_nonneg_right ?_ hD_inv_pos.le
    refine mul_le_mul_of_nonneg_right ?_ htx_pos_r.le
    linarith
  exact lt_of_le_of_lt hgap_real (lt_of_lt_of_le hL_lt hmono_eps)

/-- **Erdős Problem #1101, Part 2**: There exists a good sequence `u : ℕ → ℕ` with sub-exponential
growth, i.e., `log(u n) = o(n)` as `n → ∞`. -/
theorem erdos_1101.parts.ii :
    ∃ u, IsGood u ∧ (fun n => Real.log (u n : ℝ)) =o[atTop] (fun n => (n : ℝ)) := by
  obtain ⟨U, hU⟩ := exists_good_config
  exact ⟨seqOf U, isGood_of_avoiding U hU, log_seqOf_isLittleO U⟩

end Erdos1101
