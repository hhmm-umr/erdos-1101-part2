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

public import Erdos1101.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Instances.Nat

/-!
# Chebyshev Block Primes and Block Configuration Space

For each block index `b : ℕ` (corresponding to level `k = b + 4`), we define the prime pool
`primePool b = {p prime | 16^(b + 4) ≤ p < 16^(b + 5)}`. Using Chebyshev's elementary bounds
on `π(x)`, we show that `16^(b + 4) ≤ (b + 4) * #(primePool b)` and `2 * (b + 4) ≤ #(primePool b)`
for all `b : ℕ`.

We then package the block configuration space `∀ b : ℕ, BlockChoice b`, where `BlockChoice b`
consists of `(b + 4)`-element subsets of `primePool b`, together with the deterministic index
decomposition (`blockOf`, `blockLevel`, `B`) and the resulting strictly increasing, pairwise
coprime, sub-exponential sequence `seqOf U : ℕ → ℕ`.
-/

@[expose] public section

open Nat Filter Asymptotics

namespace Erdos1101

/-! ### Prime pools and Chebyshev block lower bound -/

/-- Primes in the dyadic-16 block `[16^(b + 4), 16^(b + 5))`. -/
def primePool (b : ℕ) : Finset ℕ :=
  (Finset.Ico (16 ^ (b + 4)) (16 ^ (b + 5))).filter Nat.Prime

lemma mem_primePool {b p : ℕ} :
    p ∈ primePool b ↔ 16 ^ (b + 4) ≤ p ∧ p < 16 ^ (b + 5) ∧ p.Prime := by
  simp [primePool, and_assoc]

private lemma not_prime_sixteen_pow (k : ℕ) (hk : 1 ≤ k) : ¬ (16 ^ k).Prime := by
  intro hp
  have hdvd : 2 ∣ 16 ^ k := dvd_pow (by decide : 2 ∣ 16) (by omega)
  rcases hp.eq_one_or_self_of_dvd 2 hdvd with h | h
  · omega
  · have hge : 16 ≤ 16 ^ k := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk)
    omega

/-- The cardinality of `primePool b` equals `π(16^(b + 5)) - π(16^(b + 4))`. -/
lemma primePool_card_eq (b : ℕ) :
    (primePool b).card = Nat.primeCounting (16 ^ (b + 5)) - Nat.primeCounting (16 ^ (b + 4)) := by
  have hsub :
      (Finset.range (16 ^ (b + 4) + 1)).filter Nat.Prime ⊆
      (Finset.range (16 ^ (b + 5) + 1)).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    refine ⟨lt_of_lt_of_le hp.1 ?_, hp.2⟩
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by norm_num) (by omega)) 1
  have hdiff :
      primePool b =
      (Finset.range (16 ^ (b + 5) + 1)).filter Nat.Prime \
      (Finset.range (16 ^ (b + 4) + 1)).filter Nat.Prime := by
    ext p
    simp only [mem_primePool, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hlo, hhi, hp⟩
      refine ⟨⟨by omega, hp⟩, ?_⟩
      intro ⟨hlt, _⟩
      have heq : p = 16 ^ (b + 4) := by omega
      exact not_prime_sixteen_pow (b + 4) (by omega) (heq ▸ hp)
    · rintro ⟨⟨hhi, hp⟩, hnot⟩
      have hge : 16 ^ (b + 4) + 1 ≤ p := by
        by_contra hlt
        exact hnot ⟨by omega, hp⟩
      have hne : p ≠ 16 ^ (b + 5) := fun heq =>
        not_prime_sixteen_pow (b + 5) (by omega) (heq ▸ hp)
      exact ⟨by omega, by omega, hp⟩
  rw [hdiff, Finset.card_sdiff_of_subset hsub]
  simp only [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]

private lemma chebyshev_aux_nat (k : ℕ) (hk : 2 ≤ k) : k * (k + 1) ≤ 2 * (k - 1) * 4 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have h4 : 4 ^ (m + 1) = 4 * 4 ^ m := by ring
    rw [h4]
    have h1 : m - 1 + 1 = m := by omega
    have h2 : 2 * m * (4 * 4 ^ m) = 4 * (2 * m * 4 ^ m) := by ring
    have h3 : 2 * (m - 1) * 4 ^ m ≤ 2 * m * 4 ^ m := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    have h4' : m * (m + 1) ≤ 2 * m * 4 ^ m := le_trans ih h3
    have h5 : (m + 1) * (m + 2) ≤ 4 * (m * (m + 1)) := by nlinarith
    calc
      (m + 1) * (m + 1 + 1) = (m + 1) * (m + 2) := by ring
      _ ≤ 4 * (m * (m + 1)) := h5
      _ ≤ 4 * (2 * m * 4 ^ m) := Nat.mul_le_mul_left 4 h4'
      _ = 2 * (m + 1 - 1) * (4 * 4 ^ m) := by
        have : m + 1 - 1 = m := by omega
        rw [this]; ring

/-- Elementary Chebyshev lower bound: every block `[16^(b + 4), 16^(b + 5))` contains at least
`16^(b + 4) / (b + 4)` primes. -/
theorem chebyshev_block_prime_bound (b : ℕ) :
    16 ^ (b + 4) ≤ (b + 4) * (primePool b).card := by
  set k : ℕ := b + 4
  have hk2 : 2 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk1_pos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  -- Lower bound on π(16^(k+1))
  have hge4 : 4 ≤ 16 ^ (k + 1) :=
    le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ k + 1))
  have hlow_raw := Chebyshev.pi_ge_of_four_le hge4
  have hlog_hi : Real.log ((16 ^ (k + 1) : ℕ) : ℝ) = 4 * (k + 1 : ℝ) * Real.log 2 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num,
      Real.log_pow]
    push_cast
    ring
  have hlow : (4 : ℝ) * (16 : ℝ) ^ k / (k + 1 : ℝ) ≤ (Nat.primeCounting (16 ^ (k + 1)) : ℝ) := by
    refine le_trans ?_ hlow_raw
    rw [hlog_hi]
    have h16 : ((16 ^ (k + 1) : ℕ) : ℝ) = 16 * (16 : ℝ) ^ k := by
      push_cast; ring
    rw [h16]
    field_simp [hlog2_pos.ne', hk1_pos.ne']
    ring_nf
    rfl
  -- Upper bound on π(16^k)
  have hgt1_nat : 1 < 16 ^ k :=
    lt_of_lt_of_le (by norm_num : 1 < 16)
      (Nat.pow_le_pow_right (by norm_num : 0 < 16) (by omega : 1 ≤ k))
  have hgt1 : (1 : ℝ) < ((16 ^ k : ℕ) : ℝ) := by exact_mod_cast hgt1_nat
  have hup_raw := Chebyshev.pi_le_log4_mul_div hgt1
  have hfloor : ⌊((16 ^ k : ℕ) : ℝ)⌋₊ = 16 ^ k := Nat.floor_natCast _
  have hsqrt : Real.sqrt ((16 ^ k : ℕ) : ℝ) = (4 : ℝ) ^ k := by
    rw [Nat.cast_pow, Nat.cast_ofNat, show (16 : ℝ) ^ k = ((4 : ℝ) ^ k) ^ 2 by
      rw [← pow_mul, mul_comm, pow_mul]; norm_num, Real.sqrt_sq (by positivity)]
  have hlog_sqrt : Real.log (Real.sqrt ((16 ^ k : ℕ) : ℝ)) = 2 * (k : ℝ) * Real.log 2 := by
    rw [hsqrt, Real.log_pow, show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    ring
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    ring
  have hup : (Nat.primeCounting (16 ^ k) : ℝ) ≤ (16 : ℝ) ^ k / (k : ℝ) + (4 : ℝ) ^ k := by
    rw [hfloor, hlog_sqrt, hsqrt, hlog4] at hup_raw
    refine le_trans hup_raw (le_of_eq ?_)
    push_cast
    field_simp [hlog2_pos.ne', hk_pos.ne']
  -- Subtract and verify the algebraic margin
  have hmono : Nat.primeCounting (16 ^ k) ≤ Nat.primeCounting (16 ^ (k + 1)) :=
    Nat.monotone_primeCounting (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hdiff_real :
      ((primePool b).card : ℝ) =
      (Nat.primeCounting (16 ^ (k + 1)) : ℝ) - (Nat.primeCounting (16 ^ k) : ℝ) := by
    rw [primePool_card_eq, Nat.cast_sub hmono]
  have haux : ((k * (k + 1) : ℕ) : ℝ) ≤ ((2 * (k - 1) * 4 ^ k : ℕ) : ℝ) := by
    exact_mod_cast chebyshev_aux_nat k hk2
  have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    have h1k : 1 ≤ k := by omega
    rw [Nat.cast_sub h1k, Nat.cast_one]
  have haux' : (k : ℝ) * ((k : ℝ) + 1) ≤ 2 * ((k : ℝ) - 1) * (4 : ℝ) ^ k := by
    simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, hk_sub] using haux
  have h4pow_pos : (0 : ℝ) < (4 : ℝ) ^ k := by positivity
  have h16eq : (16 : ℝ) ^ k = (4 : ℝ) ^ k * (4 : ℝ) ^ k := by
    rw [← mul_pow]; norm_num
  have hmargin :
      (16 : ℝ) ^ k / (k : ℝ) ≤
      (4 : ℝ) * (16 : ℝ) ^ k / (k + 1 : ℝ) - ((16 : ℝ) ^ k / (k : ℝ) + (4 : ℝ) ^ k) := by
    rw [le_sub_iff_add_le]
    have hkey : (4 : ℝ) ^ k * ((k : ℝ) * ((k : ℝ) + 1)) ≤
        (4 : ℝ) ^ k * (2 * ((k : ℝ) - 1) * (4 : ℝ) ^ k) :=
      mul_le_mul_of_nonneg_left haux' h4pow_pos.le
    have hkey2 : (4 : ℝ) ^ k * ((k : ℝ) * ((k : ℝ) + 1)) ≤ 2 * ((k : ℝ) - 1) * (16 : ℝ) ^ k := by
      linarith [show (4 : ℝ) ^ k * (2 * ((k : ℝ) - 1) * (4 : ℝ) ^ k) =
        2 * ((k : ℝ) - 1) * (16 : ℝ) ^ k by rw [h16eq]; ring]
    rw [show (16 : ℝ) ^ k / (k : ℝ) + ((16 : ℝ) ^ k / (k : ℝ) + (4 : ℝ) ^ k) =
      2 * (16 : ℝ) ^ k / (k : ℝ) + (4 : ℝ) ^ k by ring]
    rw [le_div_iff₀ hk1_pos]
    have hmul : (2 * (16 : ℝ) ^ k / (k : ℝ) + (4 : ℝ) ^ k) * ((k : ℝ) + 1) * (k : ℝ) ≤
        4 * (16 : ℝ) ^ k * (k : ℝ) := by
      have hsimp : (2 * (16 : ℝ) ^ k / (k : ℝ) + (4 : ℝ) ^ k) * ((k : ℝ) + 1) * (k : ℝ) =
          2 * (16 : ℝ) ^ k * ((k : ℝ) + 1) + (4 : ℝ) ^ k * ((k : ℝ) * ((k : ℝ) + 1)) := by
        field_simp [hk_pos.ne']
      rw [hsimp]
      linarith
    exact le_of_mul_le_mul_right hmul hk_pos
  have hreal : (16 : ℝ) ^ k / (k : ℝ) ≤ ((primePool b).card : ℝ) := by
    linarith [hdiff_real, hlow, hup, hmargin]
  have hreal2 : (16 : ℝ) ^ k ≤ (k : ℝ) * ((primePool b).card : ℝ) := by
    rwa [div_le_iff₀ hk_pos, mul_comm] at hreal
  exact_mod_cast hreal2

private lemma two_mul_sq_le_sixteen_pow (k : ℕ) (hk : 1 ≤ k) : 2 * k ^ 2 ≤ 16 ^ k := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    calc
      2 * (m + 1) ^ 2 ≤ 16 * (2 * m ^ 2) := by nlinarith
      _ ≤ 16 * 16 ^ m := Nat.mul_le_mul_left 16 ih
      _ = 16 ^ (m + 1) := by ring

/-- Every prime pool `primePool b` has at least `2 * (b + 4)` primes. -/
theorem two_mul_le_primePool_card (b : ℕ) : 2 * (b + 4) ≤ (primePool b).card := by
  have h1 := chebyshev_block_prime_bound b
  have h2 := two_mul_sq_le_sixteen_pow (b + 4) (by omega)
  nlinarith

/-! ### Block configuration space -/

/-- A valid choice of `b + 4` distinct primes from block `b`. -/
abbrev BlockChoice (b : ℕ) : Type :=
  { S : Finset ℕ // S ∈ (primePool b).powersetCard (b + 4) }

lemma BlockChoice.subset_primePool {b : ℕ} (c : BlockChoice b) : c.1 ⊆ primePool b :=
  (Finset.mem_powersetCard.mp c.2).1

lemma BlockChoice.card_eq {b : ℕ} (c : BlockChoice b) : c.1.card = b + 4 :=
  (Finset.mem_powersetCard.mp c.2).2

instance instNonemptyBlockChoice (b : ℕ) : Nonempty (BlockChoice b) := by
  have hle : b + 4 ≤ (primePool b).card := by
    have := two_mul_le_primePool_card b
    omega
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
  exact ⟨⟨S, Finset.mem_powersetCard.mpr ⟨hSsub, hScard⟩⟩⟩

lemma card_blockChoice (b : ℕ) :
    Fintype.card (BlockChoice b) = (primePool b).card.choose (b + 4) := by
  rw [Fintype.card_coe, Finset.card_powersetCard]

/-! ### Deterministic block indexing -/

/-- The starting sequence index of block `b`, equal to `∑_{j < b} (j + 4)`. -/
def blockStart (b : ℕ) : ℕ :=
  ∑ j ∈ Finset.range b, (j + 4)

@[simp]
lemma blockStart_zero : blockStart 0 = 0 := by
  simp [blockStart]

lemma blockStart_succ (b : ℕ) : blockStart (b + 1) = blockStart b + (b + 4) := by
  simp [blockStart, Finset.sum_range_succ]

lemma two_mul_blockStart (b : ℕ) : 2 * blockStart b = b * (b + 7) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [blockStart_succ]
    linarith

lemma blockStart_strictMono : StrictMono blockStart := by
  refine strictMono_nat_of_lt_succ fun b => ?_
  rw [blockStart_succ]
  omega

lemma blockStart_mono : Monotone blockStart :=
  blockStart_strictMono.monotone

lemma exists_lt_blockStart_succ (i : ℕ) : ∃ b, i < blockStart (b + 1) := by
  refine ⟨i, ?_⟩
  have h := two_mul_blockStart (i + 1)
  nlinarith

/-- The deterministic block index `b` containing sequence index `i`. -/
def blockOf (i : ℕ) : ℕ :=
  Nat.find (exists_lt_blockStart_succ i)

lemma lt_blockStart_succ_blockOf (i : ℕ) : i < blockStart (blockOf i + 1) :=
  Nat.find_spec (exists_lt_blockStart_succ i)

lemma blockStart_blockOf_le (i : ℕ) : blockStart (blockOf i) ≤ i := by
  cases h : blockOf i with
  | zero => simp
  | succ b =>
    have hmin := Nat.find_min (exists_lt_blockStart_succ i) (by omega : b < blockOf i)
    omega

lemma blockOf_eq_of_mem {i b : ℕ} (h1 : blockStart b ≤ i) (h2 : i < blockStart (b + 1)) :
    blockOf i = b := by
  have hle : blockOf i ≤ b := Nat.find_min' (exists_lt_blockStart_succ i) h2
  have hge : b ≤ blockOf i := by
    by_contra hlt
    have hlt' : blockOf i + 1 ≤ b := by omega
    have := lt_of_lt_of_le (lt_blockStart_succ_blockOf i) (blockStart_mono hlt')
    omega
  omega

lemma blockOf_lt_iff {i b : ℕ} : blockOf i < b ↔ i < blockStart b := by
  constructor
  · intro h
    exact lt_of_lt_of_le (lt_blockStart_succ_blockOf i) (blockStart_mono (by omega))
  · intro h
    by_contra hge
    have := le_trans (blockStart_mono (by omega : b ≤ blockOf i)) (blockStart_blockOf_le i)
    omega

lemma blockOf_mono : Monotone blockOf := by
  intro i j hij
  exact Nat.find_min' (exists_lt_blockStart_succ i)
    (lt_of_le_of_lt hij (lt_blockStart_succ_blockOf j))

lemma blockOf_le_self (i : ℕ) : blockOf i ≤ i := by
  refine Nat.find_min' (exists_lt_blockStart_succ i) ?_
  have h := two_mul_blockStart (i + 1)
  nlinarith

lemma blockOf_sq_le (i : ℕ) : (blockOf i) ^ 2 ≤ 2 * i := by
  have h1 := blockStart_blockOf_le i
  have h2 := two_mul_blockStart (blockOf i)
  nlinarith

/-- The level `k(i) = blockOf i + 4` of index `i`. -/
def blockLevel (i : ℕ) : ℕ :=
  blockOf i + 4

lemma blockLevel_mono : Monotone blockLevel :=
  fun _ _ h => Nat.add_le_add_right (blockOf_mono h) 4

lemma four_le_blockLevel (i : ℕ) : 4 ≤ blockLevel i := by
  simp [blockLevel]

lemma lt_blockLevel_sq (i : ℕ) : i < (blockLevel i) ^ 2 := by
  have h1 := lt_blockStart_succ_blockOf i
  have h2 := two_mul_blockStart (blockOf i + 1)
  simp only [blockLevel]
  nlinarith

lemma tendsto_blockLevel : Tendsto blockLevel atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  refine ⟨M ^ 2, fun i hi => ?_⟩
  have h := lt_blockLevel_sq i
  nlinarith

/-- Position of index `i` inside its block `blockOf i`. -/
def posInBlock (i : ℕ) : ℕ :=
  i - blockStart (blockOf i)

lemma posInBlock_lt (i : ℕ) : posInBlock i < blockOf i + 4 := by
  have h1 := blockStart_blockOf_le i
  have h2 := lt_blockStart_succ_blockOf i
  rw [blockStart_succ] at h2
  simp only [posInBlock]
  omega

lemma blockStart_add_posInBlock (i : ℕ) : blockStart (blockOf i) + posInBlock i = i := by
  have h1 := blockStart_blockOf_le i
  simp only [posInBlock]
  omega

lemma blockOf_blockStart_add (b r : ℕ) (hr : r < b + 4) :
    blockOf (blockStart b + r) = b := by
  refine blockOf_eq_of_mem (by omega) ?_
  rw [blockStart_succ]
  omega

lemma posInBlock_blockStart_add (b r : ℕ) (hr : r < b + 4) :
    posInBlock (blockStart b + r) = r := by
  simp only [posInBlock, blockOf_blockStart_add b r hr]
  omega

/-- Deterministic lower envelope `B i = 16^(blockLevel i)` for `u i`. -/
def B (i : ℕ) : ℕ :=
  16 ^ blockLevel i

lemma B_pos (i : ℕ) : 0 < B i := by
  simp [B]

lemma B_mono : Monotone B :=
  fun _ _ h => Nat.pow_le_pow_right (by norm_num) (blockLevel_mono h)

lemma sixteen_pow_four_le_B (i : ℕ) : 16 ^ 4 ≤ B i :=
  Nat.pow_le_pow_right (by norm_num) (four_le_blockLevel i)

lemma prod_B_blockStart (b : ℕ) :
    ∏ i ∈ Finset.range (blockStart b), B i =
    ∏ j ∈ Finset.range b, (16 ^ (j + 4)) ^ (j + 4) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [blockStart_succ, Finset.prod_range_add, ih,
      Finset.prod_range_succ (f := fun j => (16 ^ (j + 4)) ^ (j + 4))]
    congr 1
    calc
      ∏ x ∈ Finset.range (b + 4), B (blockStart b + x)
          = ∏ _x ∈ Finset.range (b + 4), 16 ^ (b + 4) := by
            refine Finset.prod_congr rfl fun x hx => ?_
            rw [Finset.mem_range] at hx
            simp [B, blockLevel, blockOf_blockStart_add b x hx]
      _ = (16 ^ (b + 4)) ^ (b + 4) := by simp

/-! ### Convergence of `∑ 1 / B i` -/

lemma sum_one_div_B_blockStart (b : ℕ) :
    ∑ i ∈ Finset.range (blockStart b), (1 / (B i : ℝ)) =
    ∑ j ∈ Finset.range b, ((j + 4 : ℝ) / (16 : ℝ) ^ (j + 4)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [blockStart_succ, Finset.sum_range_add, ih,
      Finset.sum_range_succ (f := fun j => ((j + 4 : ℝ) / (16 : ℝ) ^ (j + 4)))]
    congr 1
    calc
      ∑ x ∈ Finset.range (b + 4), (1 / (B (blockStart b + x) : ℝ))
          = ∑ _x ∈ Finset.range (b + 4), (1 / (16 : ℝ) ^ (b + 4)) := by
            refine Finset.sum_congr rfl fun x hx => ?_
            rw [Finset.mem_range] at hx
            simp [B, blockLevel, blockOf_blockStart_add b x hx]
      _ = ((b + 4 : ℝ) / (16 : ℝ) ^ (b + 4)) := by
            simp [div_eq_mul_inv]

lemma sum_one_div_B_blockStart_le (b : ℕ) :
    ∑ i ∈ Finset.range (blockStart b), (1 / (B i : ℝ)) ≤ 1 / 2 := by
  rw [sum_one_div_B_blockStart]
  have hterm : ∀ j : ℕ, ((j + 4 : ℝ) / (16 : ℝ) ^ (j + 4)) ≤ (1 / 8 : ℝ) ^ (j + 4) := by
    intro j
    have hnat : j + 4 ≤ 2 ^ (j + 4) := Nat.le_of_lt (Nat.lt_two_pow_self)
    have hreal : (j + 4 : ℝ) ≤ (2 : ℝ) ^ (j + 4) := by exact_mod_cast hnat
    have h16 : (16 : ℝ) ^ (j + 4) = (2 : ℝ) ^ (j + 4) * (8 : ℝ) ^ (j + 4) := by
      rw [← mul_pow]; norm_num
    rw [h16, one_div_pow, div_le_iff₀ (by positivity)]
    calc
      (j + 4 : ℝ) ≤ (2 : ℝ) ^ (j + 4) := hreal
      _ = (1 / (8 : ℝ) ^ (j + 4)) * ((2 : ℝ) ^ (j + 4) * (8 : ℝ) ^ (j + 4)) := by
        field_simp
  calc
    ∑ j ∈ Finset.range b, ((j + 4 : ℝ) / (16 : ℝ) ^ (j + 4))
        ≤ ∑ j ∈ Finset.range b, (1 / 8 : ℝ) ^ (j + 4) :=
          Finset.sum_le_sum fun j _ => hterm j
    _ = (1 / 8 : ℝ) ^ 4 * ∑ j ∈ Finset.range b, (1 / 8 : ℝ) ^ j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [pow_add, mul_comm]
    _ = (1 / 8 : ℝ) ^ 4 * (((1 / 8 : ℝ) ^ b - 1) / ((1 / 8 : ℝ) - 1)) := by
          rw [geom_sum_eq (by norm_num : (1 / 8 : ℝ) ≠ 1)]
    _ ≤ (1 / 8 : ℝ) ^ 4 * (8 / 7 : ℝ) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have hpow : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ b := by positivity
          rw [show ((1 / 8 : ℝ) ^ b - 1) / ((1 / 8 : ℝ) - 1) = (1 - (1 / 8 : ℝ) ^ b) * (8 / 7) by
            ring]
          linarith
    _ ≤ 1 / 2 := by norm_num

lemma summable_one_div_B : Summable (fun i : ℕ => 1 / (B i : ℝ)) := by
  refine summable_of_sum_range_le (c := 1 / 2) (fun i => by positivity) fun n => ?_
  have hle : n ≤ blockStart n := by
    have h := two_mul_blockStart n
    nlinarith
  calc
    ∑ i ∈ Finset.range n, (1 / (B i : ℝ))
        ≤ ∑ i ∈ Finset.range (blockStart n), (1 / (B i : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun _ _ _ => by positivity
    _ ≤ 1 / 2 := sum_one_div_B_blockStart_le n

lemma tsum_one_div_B_le_half : ∑' i : ℕ, (1 / (B i : ℝ)) ≤ 1 / 2 := by
  refine Real.tsum_le_of_sum_range_le (fun i => by positivity) fun n => ?_
  have hle : n ≤ blockStart n := by
    have h := two_mul_blockStart n
    nlinarith
  calc
    ∑ i ∈ Finset.range n, (1 / (B i : ℝ))
        ≤ ∑ i ∈ Finset.range (blockStart n), (1 / (B i : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hle) fun _ _ _ => by positivity
    _ ≤ 1 / 2 := sum_one_div_B_blockStart_le n

/-! ### Sequences generated by block configurations -/

/-- Element `i` of a configuration determined by a finite prefix `pref` of length `K`. -/
noncomputable def seqOfPref {K : ℕ} (pref : ∀ b : Fin K, BlockChoice b)
    (i : ℕ) (hi : blockOf i < K) : ℕ :=
  (pref ⟨blockOf i, hi⟩).1.orderEmbOfFin (pref ⟨blockOf i, hi⟩).card_eq
    ⟨posInBlock i, posInBlock_lt i⟩

/-- The strictly increasing prime sequence associated to a full block configuration `U`. -/
noncomputable def seqOf (U : ∀ b : ℕ, BlockChoice b) (i : ℕ) : ℕ :=
  (U (blockOf i)).1.orderEmbOfFin (U (blockOf i)).card_eq ⟨posInBlock i, posInBlock_lt i⟩

lemma seqOfPref_eq_seqOf {K : ℕ} (U : ∀ b : ℕ, BlockChoice b) (i : ℕ) (hi : blockOf i < K) :
    seqOfPref (fun b : Fin K => U b.1) i hi = seqOf U i := rfl

lemma seqOf_mem_block (U : ∀ b : ℕ, BlockChoice b) (i : ℕ) :
    seqOf U i ∈ (U (blockOf i)).1 :=
  Finset.orderEmbOfFin_mem _ _ _

lemma seqOf_mem_primePool (U : ∀ b : ℕ, BlockChoice b) (i : ℕ) :
    seqOf U i ∈ primePool (blockOf i) :=
  (U (blockOf i)).subset_primePool (seqOf_mem_block U i)

lemma seqOfPref_mem_primePool {K : ℕ} (pref : ∀ b : Fin K, BlockChoice b)
    (i : ℕ) (hi : blockOf i < K) :
    seqOfPref pref i hi ∈ primePool (blockOf i) :=
  (pref ⟨blockOf i, hi⟩).subset_primePool (Finset.orderEmbOfFin_mem _ _ _)

lemma seqOf_prime (U : ∀ b : ℕ, BlockChoice b) (i : ℕ) : (seqOf U i).Prime :=
  (mem_primePool.mp (seqOf_mem_primePool U i)).2.2

lemma seqOfPref_prime {K : ℕ} (pref : ∀ b : Fin K, BlockChoice b)
    (i : ℕ) (hi : blockOf i < K) : (seqOfPref pref i hi).Prime :=
  (mem_primePool.mp (seqOfPref_mem_primePool pref i hi)).2.2

lemma B_le_seqOf (U : ∀ b : ℕ, BlockChoice b) (i : ℕ) : B i ≤ seqOf U i :=
  (mem_primePool.mp (seqOf_mem_primePool U i)).1

lemma B_le_seqOfPref {K : ℕ} (pref : ∀ b : Fin K, BlockChoice b)
    (i : ℕ) (hi : blockOf i < K) : B i ≤ seqOfPref pref i hi :=
  (mem_primePool.mp (seqOfPref_mem_primePool pref i hi)).1

lemma seqOf_lt_sixteen_mul_B (U : ∀ b : ℕ, BlockChoice b) (i : ℕ) :
    seqOf U i < 16 * B i := by
  have h := (mem_primePool.mp (seqOf_mem_primePool U i)).2.1
  simpa [B, blockLevel, pow_succ, mul_comm] using h

lemma seqOfPref_lt_sixteen_mul_B {K : ℕ} (pref : ∀ b : Fin K, BlockChoice b)
    (i : ℕ) (hi : blockOf i < K) : seqOfPref pref i hi < 16 * B i := by
  have h := (mem_primePool.mp (seqOfPref_mem_primePool pref i hi)).2.1
  simpa [B, blockLevel, pow_succ, mul_comm] using h

lemma seqOf_strictMono (U : ∀ b : ℕ, BlockChoice b) : StrictMono (seqOf U) := by
  intro i j hij
  rcases lt_or_eq_of_le (blockOf_mono hij.le) with hlt | heq
  · have hi := (mem_primePool.mp (seqOf_mem_primePool U i)).2.1
    have hj := (mem_primePool.mp (seqOf_mem_primePool U j)).1
    have hpow : 16 ^ (blockOf i + 5) ≤ 16 ^ (blockOf j + 4) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · simp only [seqOf]
    have hpos : posInBlock i < posInBlock j := by
      have hi := blockStart_add_posInBlock i
      have hj := blockStart_add_posInBlock j
      rw [heq] at hi
      omega
    have hlem : ∀ (b1 b2 : ℕ) (hb : b1 = b2) (r1 : Fin (b1 + 4)) (r2 : Fin (b2 + 4)),
        r1.1 < r2.1 →
        (U b1).1.orderEmbOfFin (U b1).card_eq r1 < (U b2).1.orderEmbOfFin (U b2).card_eq r2 := by
      rintro b _ rfl r1 r2 hr
      exact ((U b).1.orderEmbOfFin (U b).card_eq).strictMono hr
    exact hlem (blockOf i) (blockOf j) heq ⟨posInBlock i, posInBlock_lt i⟩
      ⟨posInBlock j, posInBlock_lt j⟩ hpos

lemma seqOf_coprime (U : ∀ b : ℕ, BlockChoice b) (i j : ℕ) (hij : i ≠ j) :
    Nat.Coprime (seqOf U i) (seqOf U j) :=
  (Nat.coprime_primes (seqOf_prime U i) (seqOf_prime U j)).mpr
    (fun heq => hij ((seqOf_strictMono U).injective heq))

lemma seqOfPref_coprime {K : ℕ} (pref : ∀ b : Fin K, BlockChoice b)
    {i j : ℕ} (hi : blockOf i < K) (hj : blockOf j < K) (hij : i ≠ j) :
    Nat.Coprime (seqOfPref pref i hi) (seqOfPref pref j hj) := by
  let U : ∀ b : ℕ, BlockChoice b := fun b =>
    if h : b < K then pref ⟨b, h⟩ else Classical.arbitrary (BlockChoice b)
  have h1 : seqOfPref pref i hi = seqOf U i := by
    simp [seqOfPref, seqOf, U, hi]
  have h2 : seqOfPref pref j hj = seqOf U j := by
    simp [seqOfPref, seqOf, U, hj]
  rw [h1, h2]
  exact seqOf_coprime U i j hij

lemma mem_block_iff_exists_seqOf (U : ∀ b : ℕ, BlockChoice b) (b p : ℕ) :
    p ∈ (U b).1 ↔ ∃ i, blockOf i = b ∧ seqOf U i = p := by
  constructor
  · intro hp
    have hrange : p ∈ Set.range ((U b).1.orderEmbOfFin (U b).card_eq) := by
      rw [Finset.range_orderEmbOfFin]
      exact hp
    obtain ⟨r, hr⟩ := hrange
    refine ⟨blockStart b + r.1, blockOf_blockStart_add b r.1 r.2, ?_⟩
    simp only [seqOf]
    have hlem : ∀ (b1 : ℕ) (hb : b1 = b) (r1 : Fin (b1 + 4)), r1.1 = r.1 →
        (U b1).1.orderEmbOfFin (U b1).card_eq r1 = p := by
      rintro _ rfl r1 hr1
      have : r1 = r := Fin.ext hr1
      rw [this, hr]
    exact hlem _ (blockOf_blockStart_add b r.1 r.2) _ (posInBlock_blockStart_add b r.1 r.2)
  · rintro ⟨i, rfl, rfl⟩
    exact seqOf_mem_block U i

lemma mem_ASet_seqOf_iff (U : ∀ b : ℕ, BlockChoice b) (a : ℕ) :
    a ∈ ASet (seqOf U) ↔ ∀ b, ∀ p ∈ (U b).1, ¬ p ∣ a := by
  constructor
  · intro ha b p hp
    obtain ⟨i, _, rfl⟩ := (mem_block_iff_exists_seqOf U b p).mp hp
    exact ha i
  · intro h i
    exact h (blockOf i) (seqOf U i) (seqOf_mem_block U i)

lemma summable_one_div_seqOf (U : ∀ b : ℕ, BlockChoice b) :
    Summable (fun i : ℕ => 1 / (seqOf U i : ℝ)) := by
  refine summable_one_div_B.of_nonneg_of_le (fun i => by positivity) fun i => ?_
  have hB : (0 : ℝ) < (B i : ℝ) := by exact_mod_cast B_pos i
  have hle : (B i : ℝ) ≤ (seqOf U i : ℝ) := by exact_mod_cast B_le_seqOf U i
  exact one_div_le_one_div_of_le hB hle

/-! ### Euler-type infinite product bounds for `seqOf U` -/

private lemma one_sub_sum_le_prod_one_sub {f : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1)
    (n : ℕ) :
    1 - ∑ i ∈ Finset.range n, f i ≤ ∏ i ∈ Finset.range n, (1 - f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have hfn : 0 ≤ 1 - f n := by linarith [hf1 n]
    have hsum : 0 ≤ ∑ i ∈ Finset.range n, f i := Finset.sum_nonneg fun i _ => hf0 i
    nlinarith [mul_le_mul_of_nonneg_right ih hfn, hf0 n]

lemma summable_log_one_sub_one_div_seqOf (U : ∀ b : ℕ, BlockChoice b) :
    Summable (fun i : ℕ => Real.log (1 - 1 / (seqOf U i : ℝ))) := by
  have h := Real.summable_log_one_add_of_summable (summable_one_div_seqOf U).neg
  simpa [sub_eq_add_neg] using h

lemma one_sub_one_div_seqOf_pos (U : ∀ b : ℕ, BlockChoice b) (i : ℕ) :
    0 < 1 - 1 / (seqOf U i : ℝ) := by
  have h2 : (2 : ℝ) ≤ (seqOf U i : ℝ) := by
    exact_mod_cast (seqOf_prime U i).two_le
  have h1 : 1 / (seqOf U i : ℝ) ≤ 1 / 2 := by
    rw [one_div_le_one_div (by positivity) (by positivity)]
    exact h2
  linarith

lemma half_le_tprod_seqOf (U : ∀ b : ℕ, BlockChoice b) :
    (1 / 2 : ℝ) ≤ ∏' i : ℕ, (1 - 1 / (seqOf U i : ℝ)) := by
  have hpos := one_sub_one_div_seqOf_pos U
  have hlog_sum := summable_log_one_sub_one_div_seqOf U
  have hhas : HasProd (fun i : ℕ => 1 - 1 / (seqOf U i : ℝ))
      (Real.exp (∑' i : ℕ, Real.log (1 - 1 / (seqOf U i : ℝ)))) :=
    Real.hasProd_of_hasSum_log hpos hlog_sum.hasSum
  have htend : Tendsto (fun n : ℕ => ∏ i ∈ Finset.range n, (1 - 1 / (seqOf U i : ℝ)))
      atTop (nhds (∏' i : ℕ, (1 - 1 / (seqOf U i : ℝ)))) := by
    rw [hhas.tprod_eq]
    have ht := hlog_sum.hasSum.tendsto_sum_nat
    have hexp := (Real.continuous_exp.tendsto _).comp ht
    refine hexp.congr fun n => ?_
    simp only [Function.comp_apply, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => Real.exp_log (hpos i)
  refine ge_of_tendsto htend (Eventually.of_forall fun n => ?_)
  have hbound : 1 - ∑ i ∈ Finset.range n, (1 / (seqOf U i : ℝ)) ≤
      ∏ i ∈ Finset.range n, (1 - 1 / (seqOf U i : ℝ)) :=
    one_sub_sum_le_prod_one_sub (fun i => by positivity) (fun i => by linarith [hpos i]) n
  have hsum_le : ∑ i ∈ Finset.range n, (1 / (seqOf U i : ℝ)) ≤ 1 / 2 := by
    calc
      ∑ i ∈ Finset.range n, (1 / (seqOf U i : ℝ))
          ≤ ∑ i ∈ Finset.range n, (1 / (B i : ℝ)) := by
            refine Finset.sum_le_sum fun i _ => one_div_le_one_div_of_le
              (by exact_mod_cast B_pos i) (by exact_mod_cast B_le_seqOf U i)
      _ ≤ ∑' i : ℕ, (1 / (B i : ℝ)) :=
            summable_one_div_B.sum_le_tsum (Finset.range n) fun i _ => by positivity
      _ ≤ 1 / 2 := tsum_one_div_B_le_half
  linarith

lemma tprod_seqOf_pos (U : ∀ b : ℕ, BlockChoice b) :
    0 < ∏' i : ℕ, (1 - 1 / (seqOf U i : ℝ)) :=
  lt_of_lt_of_le (by norm_num) (half_le_tprod_seqOf U)

lemma tprod_seqOf_le_finprod (U : ∀ b : ℕ, BlockChoice b) (s : ℕ) :
    ∏' i : ℕ, (1 - 1 / (seqOf U i : ℝ)) ≤
    ∏ i ∈ Finset.range s, (1 - 1 / (seqOf U i : ℝ)) := by
  have hpos := one_sub_one_div_seqOf_pos U
  have hlog_sum := summable_log_one_sub_one_div_seqOf U
  rw [← Real.rexp_tsum_eq_tprod hpos hlog_sum]
  have hfin : ∏ i ∈ Finset.range s, (1 - 1 / (seqOf U i : ℝ)) =
      Real.exp (∑ i ∈ Finset.range s, Real.log (1 - 1 / (seqOf U i : ℝ))) := by
    rw [Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => (Real.exp_log (hpos i)).symm
  rw [hfin]
  refine Real.exp_le_exp.mpr ?_
  have hneg : ∀ i, Real.log (1 - 1 / (seqOf U i : ℝ)) ≤ 0 := fun i => by
    refine Real.log_nonpos (hpos i).le ?_
    have h0 : (0 : ℝ) ≤ 1 / (seqOf U i : ℝ) := by positivity
    linarith
  have hpos_neg : Summable (fun i : ℕ => -Real.log (1 - 1 / (seqOf U i : ℝ))) := hlog_sum.neg
  have hle := hpos_neg.sum_le_tsum (Finset.range s) fun i _ => by linarith [hneg i]
  rw [Finset.sum_neg_distrib, tsum_neg] at hle
  linarith

/-! ### Infinitude of `ASet (seqOf U)` and sub-exponential growth -/

lemma two_pow_mem_ASet_seqOf (U : ∀ b : ℕ, BlockChoice b) (r : ℕ) :
    2 ^ r ∈ ASet (seqOf U) := by
  intro i hdvd
  have hp := seqOf_prime U i
  have hdvd2 : seqOf U i ∣ 2 := hp.dvd_of_dvd_pow hdvd
  have hle : seqOf U i ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd2
  have hge : 16 ^ 4 ≤ seqOf U i := le_trans (sixteen_pow_four_le_B i) (B_le_seqOf U i)
  omega

lemma ASet_seqOf_infinite (U : ∀ b : ℕ, BlockChoice b) : (ASet (seqOf U)).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun r : ℕ => 2 ^ r) (Nat.pow_right_injective (by norm_num))
    (two_pow_mem_ASet_seqOf U)

lemma one_le_A_seqOf (U : ∀ b : ℕ, BlockChoice b) (k : ℕ) : 1 ≤ A (seqOf U) k := by
  have hmem : A (seqOf U) k ∈ ASet (seqOf U) :=
    Nat.nth_mem_of_infinite (ASet_seqOf_infinite U) k
  by_contra hlt
  have h0 : A (seqOf U) k = 0 := by omega
  rw [h0] at hmem
  exact hmem 0 (dvd_zero _)

lemma log_seqOf_isLittleO (U : ∀ b : ℕ, BlockChoice b) :
    (fun n : ℕ => Real.log (seqOf U n : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)) := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  set C : ℝ := 5 * Real.log 16
  have hlog16 : 0 < Real.log 16 := Real.log_pos (by norm_num)
  have hC : 0 < C := by positivity
  -- Choose N large enough that (√(2n) + 5) * log 16 ≤ c * n for all n ≥ N
  have hbound : ∀ᶠ n : ℕ in atTop,
      (Real.sqrt (2 * (n : ℝ)) + 5) * Real.log 16 ≤ c * (n : ℝ) := by
    obtain ⟨N, hN⟩ := exists_nat_gt ((4 * Real.log 16 / c) ^ 2 + 10 * Real.log 16 / c + 1)
    filter_upwards [eventually_ge_atTop (max N 1)] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_right N 1) hn
    have hnN : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hn
    have h1 : 5 * Real.log 16 ≤ (c / 2) * (n : ℝ) := by
      have : 10 * Real.log 16 / c < (n : ℝ) := by
        have hsq : 0 ≤ (4 * Real.log 16 / c) ^ 2 := sq_nonneg _
        linarith
      have := (div_lt_iff₀ hc).mp this
      linarith
    have h2 : Real.sqrt (2 * (n : ℝ)) * Real.log 16 ≤ (c / 2) * (n : ℝ) := by
      have hgt : (4 * Real.log 16 / c) ^ 2 < (n : ℝ) := by
        have hpos2 : 0 ≤ 10 * Real.log 16 / c := by positivity
        linarith
      have hsq : (Real.sqrt (2 * (n : ℝ)) * Real.log 16) ^ 2 ≤ ((c / 2) * (n : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        have h3 : 16 * (Real.log 16) ^ 2 / c ^ 2 < (n : ℝ) := by
          have : (4 * Real.log 16 / c) ^ 2 = 16 * (Real.log 16) ^ 2 / c ^ 2 := by ring
          linarith
        have h4 : 16 * (Real.log 16) ^ 2 < (n : ℝ) * c ^ 2 :=
          (div_lt_iff₀ (by positivity : 0 < c ^ 2)).mp h3
        nlinarith
      nlinarith [Real.sqrt_nonneg (2 * (n : ℝ))]
    linarith
  filter_upwards [hbound, eventually_ge_atTop 1] with n hn hn1
  have hu_ge : (1 : ℝ) ≤ (seqOf U n : ℝ) := by
    exact_mod_cast (seqOf_prime U n).one_le
  have hlog_nonneg : 0 ≤ Real.log (seqOf U n : ℝ) := Real.log_nonneg hu_ge
  have hu_lt : (seqOf U n : ℝ) ≤ (16 : ℝ) ^ (blockLevel n + 1) := by
    have hnat : seqOf U n ≤ 16 ^ (blockLevel n + 1) := by
      have := seqOf_lt_sixteen_mul_B U n
      have hpow : 16 * B n = 16 ^ (blockLevel n + 1) := by
        simp [B, pow_succ, mul_comm]
      omega
    exact_mod_cast hnat
  have hlog_le : Real.log (seqOf U n : ℝ) ≤ ((blockLevel n + 1 : ℕ) : ℝ) * Real.log 16 := by
    calc
      Real.log (seqOf U n : ℝ) ≤ Real.log ((16 : ℝ) ^ (blockLevel n + 1)) :=
        Real.log_le_log (by positivity) hu_lt
      _ = ((blockLevel n + 1 : ℕ) : ℝ) * Real.log 16 := Real.log_pow _ _
  have hblk_le : (blockOf n : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
    rw [Real.le_sqrt (by positivity) (by positivity)]
    exact_mod_cast blockOf_sq_le n
  have hlev_le : ((blockLevel n + 1 : ℕ) : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) + 5 := by
    simp only [blockLevel, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    linarith
  rw [Real.norm_of_nonneg hlog_nonneg, Real.norm_of_nonneg (by positivity)]
  calc
    Real.log (seqOf U n : ℝ) ≤ ((blockLevel n + 1 : ℕ) : ℝ) * Real.log 16 := hlog_le
    _ ≤ (Real.sqrt (2 * (n : ℝ)) + 5) * Real.log 16 :=
      mul_le_mul_of_nonneg_right hlev_le hlog16.le
    _ ≤ c * (n : ℝ) := hn

end Erdos1101
