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
public import Erdos1101.GeneratingFunction
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Totient
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Deterministic Truncation and Uniform Conditional Gap Probability Bound

This module formalizes Steps 3 and 4 of the elementary proof of Erdős Problem #1101 (Part 2):

1. **Deterministic Truncation (`X`, `bCut`, `bMax`, `sIdx`, `Rtarget`)**: For any accuracy
   parameter `ε = 1 / (m + 1)` and scale `t`, any prefix configuration up to block `bCut t`
   deterministically determines a target window length `L ≤ 3 * t` and a subset `ZTarget` of
   `[y + 1, y + L]` of exact size `Rtarget m t = t + t / (4 * (m + 1)) + 1` (for all sufficiently
   large `t ≥ t₁ m`) none of whose elements is divisible by any prime in blocks `< bCut t`.
2. **Uniform Conditional Probability Bound**: Conditioning on any prefix up to `bCut t`, the
   bad event `BadEvent m t` (that some `y ∈ [1, X t)` has every `z ∈ ZTarget` covered by the
   remaining blocks `bCut t ≤ b < bMax t`) has conditional probability at most `2^(-t)` for all
   sufficiently large `t ≥ t₀ m`.
-/

@[expose] public section

open Nat Filter

namespace Erdos1101

/-! ### Part 1: Deterministic scale parameters -/

/-- Upper envelope `X t = ∏_{i ≤ t} (16 * B i)` for any `x` with `t u x = t`. -/
def X (t : ℕ) : ℕ :=
  ∏ i ∈ Finset.range (t + 1), (16 * B i)

lemma X_pos (t : ℕ) : 0 < X t :=
  Finset.prod_pos fun i _ => Nat.mul_pos (by norm_num) (B_pos i)

lemma three_mul_lt_X (t : ℕ) : 3 * t < X t := by
  have hlin : 3 * t < 16 ^ (t + 1) := by
    induction t with
    | zero => norm_num
    | succ t ih =>
      have hpos : 1 ≤ 16 ^ (t + 1) := Nat.one_le_pow _ _ (by norm_num)
      rw [pow_succ 16 (t + 1)]
      omega
  have hpow : 16 ^ (t + 1) ≤ X t := by
    calc
      16 ^ (t + 1) = ∏ _i ∈ Finset.range (t + 1), 16 := by simp
      _ ≤ ∏ i ∈ Finset.range (t + 1), (16 * B i) :=
        Finset.prod_le_prod fun i _ => Nat.le_mul_of_pos_right 16 (B_pos i)
  omega

lemma X_le_pow (t : ℕ) : X t ≤ 16 ^ ((t + 5) * (t + 1)) := by
  calc
    X t = ∏ i ∈ Finset.range (t + 1), (16 * B i) := rfl
    _ ≤ ∏ _i ∈ Finset.range (t + 1), 16 ^ (t + 5) := by
      refine Finset.prod_le_prod fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hbi : blockOf i ≤ t := le_trans (blockOf_le_self i) (by omega)
      have hlev : blockLevel i + 1 ≤ t + 5 := by simp [blockLevel]; omega
      calc
        16 * B i = 16 ^ (blockLevel i + 1) := by simp [B, pow_succ, mul_comm]
        _ ≤ 16 ^ (t + 5) := Nat.pow_le_pow_right (by norm_num) hlev
    _ = (16 ^ (t + 5)) ^ (t + 1) := by simp
    _ = 16 ^ ((t + 5) * (t + 1)) := by rw [← pow_mul]

/-- Prefix cutoff block index `bCut t = ⌊log_16(3 * t)⌋`. -/
def bCut (t : ℕ) : ℕ :=
  Nat.log 16 (3 * t)

lemma three_mul_lt_sixteen_pow (t b : ℕ) (hb : bCut t ≤ b) : 3 * t < 16 ^ (b + 4) := by
  by_cases ht : t = 0
  · subst ht; positivity
  · have hlt : 3 * t < 16 ^ (Nat.log 16 (3 * t) + 1) :=
      Nat.lt_pow_succ_log_self (by norm_num : 1 < 16) (3 * t)
    have hpow : 16 ^ (Nat.log 16 (3 * t) + 1) ≤ 16 ^ (b + 4) :=
      Nat.pow_le_pow_right (by norm_num) (by simp only [bCut] at hb; omega)
    omega

/-- Horizon block index `bMax t = ⌊log_16(2 * X t)⌋`. Every prime in blocks `≥ bMax t` exceeds
`2 * X t`. -/
def bMax (t : ℕ) : ℕ :=
  Nat.log 16 (2 * X t)

lemma bCut_le_bMax (t : ℕ) : bCut t ≤ bMax t := by
  refine Nat.log_mono_right ?_
  have := three_mul_lt_X t
  omega

lemma two_mul_X_lt_sixteen_pow (t b : ℕ) (hb : bMax t ≤ b) : 2 * X t < 16 ^ (b + 4) := by
  have hlt : 2 * X t < 16 ^ (Nat.log 16 (2 * X t) + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num : 1 < 16) (2 * X t)
  have hpow : 16 ^ (Nat.log 16 (2 * X t) + 1) ≤ 16 ^ (b + 4) :=
    Nat.pow_le_pow_right (by norm_num) (by simp only [bMax] at hb; omega)
  omega

/-- Exponent upper bound `Hbound t = bMax t + 1` satisfying `2 * X t < 16 ^ Hbound t`. -/
def Hbound (t : ℕ) : ℕ :=
  bMax t + 1

lemma two_mul_X_lt_Hbound (t : ℕ) : 2 * X t < 16 ^ Hbound t :=
  Nat.lt_pow_succ_log_self (by norm_num : 1 < 16) (2 * X t)

lemma Hbound_le (t : ℕ) (ht : 4 ≤ t) : Hbound t ≤ 4 * t ^ 2 := by
  have h2X : 2 * X t < 16 ^ ((t + 5) * (t + 1) + 1) := by
    have hX := X_le_pow t
    have hpos := X_pos t
    calc
      2 * X t < 16 * X t := by omega
      _ ≤ 16 * 16 ^ ((t + 5) * (t + 1)) := Nat.mul_le_mul_left 16 hX
      _ = 16 ^ ((t + 5) * (t + 1) + 1) := by rw [pow_succ, mul_comm]
  have hlog : bMax t < (t + 5) * (t + 1) + 1 :=
    Nat.log_lt_of_lt_pow (by have := X_pos t; omega) h2X
  simp only [Hbound]
  nlinarith

private lemma le_prod_sixteen_B (s : ℕ) : s ≤ ∏ i ∈ Finset.range s, (16 * B i) := by
  have h2 : 2 ^ s ≤ ∏ i ∈ Finset.range s, (16 * B i) := by
    calc
      2 ^ s = ∏ _i ∈ Finset.range s, 2 := by simp
      _ ≤ ∏ i ∈ Finset.range s, (16 * B i) :=
        Finset.prod_le_prod fun i _ => by have := B_pos i; omega
  exact le_trans (Nat.le_of_lt Nat.lt_two_pow_self) h2

private lemma bddAbove_sIdx_set (m t : ℕ) :
    BddAbove { s : ℕ | ∏ i ∈ Finset.range s, (16 * B i) ≤ t / (10 * (m + 1)) } :=
  ⟨t / (10 * (m + 1)), fun s hs => le_trans (le_prod_sixteen_B s) hs⟩

/-- Deterministic truncation index `s(m, t)` for small moduli whose product is `≤ t / (10(m + 1))`. -/
noncomputable def sIdx (m t : ℕ) : ℕ :=
  sSup { s : ℕ | ∏ i ∈ Finset.range s, (16 * B i) ≤ t / (10 * (m + 1)) }

lemma prod_sIdx_le (m t : ℕ) (ht : 10 * (m + 1) ≤ t) :
    ∏ i ∈ Finset.range (sIdx m t), (16 * B i) ≤ t / (10 * (m + 1)) := by
  have h0 : 0 ∈ { s : ℕ | ∏ i ∈ Finset.range s, (16 * B i) ≤ t / (10 * (m + 1)) } := by
    simp only [Set.mem_ofPred_eq, Finset.range_zero, Finset.prod_empty]
    exact Nat.div_pos ht (by positivity)
  exact Nat.sSup_mem ⟨0, h0⟩ (bddAbove_sIdx_set m t)

lemma sIdx_eq_zero_of_lt (m t : ℕ) (ht : t < 10 * (m + 1)) : sIdx m t = 0 := by
  have hdiv : t / (10 * (m + 1)) = 0 := Nat.div_eq_of_lt ht
  have hempty : { s : ℕ | ∏ i ∈ Finset.range s, (16 * B i) ≤ t / (10 * (m + 1)) } = ∅ := by
    ext s
    simp only [Set.mem_ofPred_eq, hdiv, Nat.le_zero, Set.mem_empty_iff_false, iff_false]
    exact (Finset.prod_pos fun i _ => Nat.mul_pos (by norm_num) (B_pos i)).ne'
  simp [sIdx, hempty]

lemma blockOf_lt_bCut_of_lt_sIdx (m t i : ℕ) (hi : i < sIdx m t) : blockOf i < bCut t := by
  by_cases ht : t < 10 * (m + 1)
  · rw [sIdx_eq_zero_of_lt m t ht] at hi
    omega
  · have ht' : 10 * (m + 1) ≤ t := Nat.le_of_not_lt ht
    have hprod := prod_sIdx_le m t ht'
    have hfactor : 16 * B i ≤ ∏ j ∈ Finset.range (sIdx m t), (16 * B j) := by
      have hmem : i ∈ Finset.range (sIdx m t) := Finset.mem_range.mpr hi
      have h1 : ∀ j ∈ Finset.range (sIdx m t), 1 ≤ 16 * B j :=
        fun j _ => Nat.mul_pos (by norm_num) (B_pos j)
      calc
        16 * B i = (16 * B i) * 1 := (mul_one _).symm
        _ ≤ (16 * B i) * ∏ j ∈ (Finset.range (sIdx m t)).erase i, (16 * B j) :=
          Nat.mul_le_mul_left _ (Finset.one_le_prod fun j hj => h1 j (Finset.mem_of_mem_erase hj))
        _ = ∏ j ∈ Finset.range (sIdx m t), (16 * B j) :=
          Finset.mul_prod_erase (Finset.range (sIdx m t)) (fun j => 16 * B j) hmem
    have hpow : 16 ^ (blockOf i + 5) ≤ 3 * t := by
      have h1 : 16 ^ (blockOf i + 5) = 16 * B i := by simp [B, blockLevel, pow_succ, mul_comm]
      have h2 : t / (10 * (m + 1)) ≤ t := Nat.div_le_self _ _
      omega
    have hlog : blockOf i + 5 ≤ Nat.log 16 (3 * t) :=
      Nat.le_log_of_pow_le (by norm_num : 1 < 16) hpow
    simp only [bCut]
    omega

lemma tendsto_sIdx (m : ℕ) : Tendsto (sIdx m) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro S
  refine ⟨10 * (m + 1) * ∏ i ∈ Finset.range S, (16 * B i), fun t ht => ?_⟩
  have hmem : S ∈ { s : ℕ | ∏ i ∈ Finset.range s, (16 * B i) ≤ t / (10 * (m + 1)) } := by
    simp only [Set.mem_ofPred_eq]
    exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
  exact le_csSup (bddAbove_sIdx_set m t) hmem

/-- Target number of uncovered elements in `[y + 1, y + L]`. -/
def Rtarget (m t : ℕ) : ℕ :=
  t + t / (4 * (m + 1)) + 1

/-! ### Part 2: Prefix-determined density `D0Pref`, window `LPref`, and `ZTarget` -/

/-- Convenience accessor for element `i` from a prefix of length `K` (defaulting to `1` outside
the prefix). -/
noncomputable def uPref {K : ℕ} (pref : Prefix BlockChoice K) (i : ℕ) : ℕ :=
  if hi : blockOf i < K then seqOfPref pref i hi else 1

lemma uPref_eq_seqOfPref {K : ℕ} (pref : Prefix BlockChoice K) (i : ℕ) (hi : blockOf i < K) :
    uPref pref i = seqOfPref pref i hi := by
  simp [uPref, hi]

lemma uPref_fullRestrict {K : ℕ} (U : ∀ b : ℕ, BlockChoice b) (i : ℕ) (hi : blockOf i < K) :
    uPref (fullRestrict U K) i = seqOf U i := by
  rw [uPref_eq_seqOfPref _ _ hi]
  exact seqOfPref_eq_seqOf U i hi

/-- Product of the first `sIdx m t` primes determined by `pref`. -/
noncomputable def PsPref (m t : ℕ) (pref : Prefix BlockChoice (bCut t)) : ℕ :=
  ∏ i ∈ Finset.range (sIdx m t), uPref pref i

/-- Finite Euler-type density product over the first `sIdx m t` primes determined by `pref`. -/
noncomputable def D0Pref (m t : ℕ) (pref : Prefix BlockChoice (bCut t)) : ℝ :=
  ∏ i ∈ Finset.range (sIdx m t), (1 - 1 / (uPref pref i : ℝ))

lemma PsPref_pos (m t : ℕ) (pref : Prefix BlockChoice (bCut t)) : 0 < PsPref m t pref := by
  refine Finset.prod_pos fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hlt := blockOf_lt_bCut_of_lt_sIdx m t i hi
  rw [uPref_eq_seqOfPref _ _ hlt]
  exact (seqOfPref_prime pref i hlt).pos

lemma PsPref_le (m t : ℕ) (pref : Prefix BlockChoice (bCut t)) (ht : 10 * (m + 1) ≤ t) :
    PsPref m t pref ≤ t / (10 * (m + 1)) := by
  refine le_trans ?_ (prod_sIdx_le m t ht)
  refine Finset.prod_le_prod fun i hi => ?_
  rw [Finset.mem_range] at hi
  have hlt := blockOf_lt_bCut_of_lt_sIdx m t i hi
  rw [uPref_eq_seqOfPref _ _ hlt]
  exact le_of_lt (seqOfPref_lt_sixteen_mul_B pref i hlt)

lemma half_le_D0Pref (m t : ℕ) (pref : Prefix BlockChoice (bCut t)) :
    (1 / 2 : ℝ) ≤ D0Pref m t pref := by
  let U : ∀ b : ℕ, BlockChoice b := fun b =>
    if h : b < bCut t then pref ⟨b, h⟩ else Classical.arbitrary (BlockChoice b)
  have hEq : D0Pref m t pref = ∏ i ∈ Finset.range (sIdx m t), (1 - 1 / (seqOf U i : ℝ)) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hlt := blockOf_lt_bCut_of_lt_sIdx m t i hi
    have hu : uPref pref i = seqOf U i := by
      simp [uPref, hlt, seqOfPref, seqOf, U]
    rw [hu]
  rw [hEq]
  exact le_trans (half_le_tprod_seqOf U) (tprod_seqOf_le_finprod U (sIdx m t))

lemma D0Pref_le_one (m t : ℕ) (pref : Prefix BlockChoice (bCut t)) :
    D0Pref m t pref ≤ 1 := by
  refine Finset.prod_le_one₀ (fun i hi => ?_) (fun i _ => ?_)
  · rw [Finset.mem_range] at hi
    have hlt := blockOf_lt_bCut_of_lt_sIdx m t i hi
    rw [uPref_eq_seqOfPref _ _ hlt]
    have h2 : (2 : ℝ) ≤ (seqOfPref pref i hlt : ℝ) := by
      exact_mod_cast (seqOfPref_prime pref i hlt).two_le
    have : 1 / (seqOfPref pref i hlt : ℝ) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by positivity) (by positivity)]
      exact h2
    linarith
  · have : (0 : ℝ) ≤ 1 / (uPref pref i : ℝ) := by positivity
    linarith

lemma D0Pref_fullRestrict (U : ∀ b : ℕ, BlockChoice b) (m t : ℕ) :
    D0Pref m t (fullRestrict U (bCut t)) =
    ∏ i ∈ Finset.range (sIdx m t), (1 - 1 / (seqOf U i : ℝ)) := by
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  rw [uPref_fullRestrict U i (blockOf_lt_bCut_of_lt_sIdx m t i hi)]

lemma totient_PsPref (m t : ℕ) (pref : Prefix BlockChoice (bCut t)) :
    ((PsPref m t pref).totient : ℝ) = (PsPref m t pref : ℝ) * D0Pref m t pref := by
  suffices h : ∀ s ≤ sIdx m t,
      ((∏ i ∈ Finset.range s, uPref pref i).totient : ℝ) =
      ((∏ i ∈ Finset.range s, uPref pref i : ℕ) : ℝ) *
      ∏ i ∈ Finset.range s, (1 - 1 / (uPref pref i : ℝ)) by
    exact h (sIdx m t) le_rfl
  intro s hs
  induction s with
  | zero => simp
  | succ s ih =>
    have hs' : s ≤ sIdx m t := Nat.le_of_succ_le hs
    have hlt : blockOf s < bCut t := blockOf_lt_bCut_of_lt_sIdx m t s hs
    have hprime : (uPref pref s).Prime := by
      rw [uPref_eq_seqOfPref _ _ hlt]
      exact seqOfPref_prime pref s hlt
    have hcop : Nat.Coprime (∏ i ∈ Finset.range s, uPref pref i) (uPref pref s) := by
      refine Nat.Coprime.prod_left fun i hi => ?_
      rw [Finset.mem_range] at hi
      have hlti := blockOf_lt_bCut_of_lt_sIdx m t i (lt_of_lt_of_le hi hs')
      rw [uPref_eq_seqOfPref _ _ hlti, uPref_eq_seqOfPref _ _ hlt]
      exact seqOfPref_coprime pref hlti hlt (by omega)
    rw [Finset.prod_range_succ, Finset.prod_range_succ, Nat.totient_mul hcop,
      Nat.totient_prime hprime, Nat.cast_mul, ih hs']
    have hu_pos : (0 : ℝ) < (uPref pref s : ℝ) := by exact_mod_cast hprime.pos
    have hsub : ((uPref pref s - 1 : ℕ) : ℝ) = (uPref pref s : ℝ) * (1 - 1 / (uPref pref s : ℝ)) := by
      rw [Nat.cast_sub hprime.one_le, Nat.cast_one]
      field_simp [hu_pos.ne']
    rw [hsub, Nat.cast_mul]
    ring

/-- Prefix-determined window length `L = ⌊(1 + 1/(2(m+1))) * t / D_0⌋`. -/
noncomputable def LPref (m t : ℕ) (pref : Prefix BlockChoice (bCut t)) : ℕ :=
  ⌊(1 + 1 / (2 * (m + 1 : ℝ))) * (t : ℝ) / D0Pref m t pref⌋₊

lemma LPref_le_three_mul (m t : ℕ) (pref : Prefix BlockChoice (bCut t)) :
    LPref m t pref ≤ 3 * t := by
  have hD0 : (1 / 2 : ℝ) ≤ D0Pref m t pref := half_le_D0Pref m t pref
  have hD0_pos : (0 : ℝ) < D0Pref m t pref := by linarith
  have hm1 : (1 : ℝ) ≤ (m + 1 : ℝ) := by exact_mod_cast Nat.succ_pos m
  have hfac : 1 + 1 / (2 * (m + 1 : ℝ)) ≤ 3 / 2 := by
    have : 1 / (2 * (m + 1 : ℝ)) ≤ 1 / 2 := by
      rw [one_div_le_one_div (by positivity) (by positivity)]
      linarith
    linarith
  have hreal : (1 + 1 / (2 * (m + 1 : ℝ))) * (t : ℝ) / D0Pref m t pref ≤ (3 * t : ℕ) := by
    rw [div_le_iff₀ hD0_pos]
    push_cast
    nlinarith
  exact Nat.floor_le_of_le hreal

lemma LPref_lt_gap_bound (U : ∀ b : ℕ, BlockChoice b) (m t : ℕ) (ht : 1 ≤ t) :
    (LPref m t (fullRestrict U (bCut t)) : ℝ) <
    (1 + 1 / (m + 1 : ℝ)) * (t : ℝ) * (∏' i : ℕ, (1 - 1 / (seqOf U i : ℝ)))⁻¹ := by
  set D : ℝ := ∏' i : ℕ, (1 - 1 / (seqOf U i : ℝ))
  have hD_pos : 0 < D := tprod_seqOf_pos U
  have hD_le : D ≤ D0Pref m t (fullRestrict U (bCut t)) := by
    rw [D0Pref_fullRestrict]
    exact tprod_seqOf_le_finprod U (sIdx m t)
  have hD0_pos : 0 < D0Pref m t (fullRestrict U (bCut t)) := lt_of_lt_of_le hD_pos hD_le
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hL_le : (LPref m t (fullRestrict U (bCut t)) : ℝ) ≤
      (1 + 1 / (2 * (m + 1 : ℝ))) * (t : ℝ) / D0Pref m t (fullRestrict U (bCut t)) :=
    Nat.floor_le (by positivity)
  have hstep1 :
      (1 + 1 / (2 * (m + 1 : ℝ))) * (t : ℝ) / D0Pref m t (fullRestrict U (bCut t)) ≤
      (1 + 1 / (2 * (m + 1 : ℝ))) * (t : ℝ) / D :=
    div_le_div_of_nonneg_left (by positivity) hD_pos hD_le
  have hstep2 :
      (1 + 1 / (2 * (m + 1 : ℝ))) * (t : ℝ) / D <
      (1 + 1 / (m + 1 : ℝ)) * (t : ℝ) * D⁻¹ := by
    rw [div_eq_mul_inv]
    refine mul_lt_mul_of_pos_right ?_ (inv_pos.mpr hD_pos)
    refine mul_lt_mul_of_pos_right ?_ ht_pos
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have : 1 / (2 * (m + 1 : ℝ)) < 1 / (m + 1 : ℝ) := by
      rw [one_div_lt_one_div (by positivity) hm_pos]
      linarith
    linarith
  exact lt_of_le_of_lt (le_trans hL_le hstep1) hstep2

/-- Integers in `[y + 1, y + L]` not divisible by any prime in the first `bCut t` blocks. -/
noncomputable def uncoveredSet (m t : ℕ) (pref : Prefix BlockChoice (bCut t)) (y : ℕ) : Finset ℕ :=
  (Finset.Icc (y + 1) (y + LPref m t pref)).filter
    fun z => ∀ b : Fin (bCut t), ∀ p ∈ (pref b).1, ¬ p ∣ z

/-- Deterministic subset of `uncoveredSet` obtained by taking its first `Rtarget m t` elements in
increasing order. -/
noncomputable def ZTarget (m t : ℕ) (pref : Prefix BlockChoice (bCut t)) (y : ℕ) : Finset ℕ :=
  (((uncoveredSet m t pref y).sort (· ≤ ·)).take (Rtarget m t)).toFinset

lemma ZTarget_subset (m t : ℕ) (pref : Prefix BlockChoice (bCut t)) (y : ℕ) :
    ZTarget m t pref y ⊆ uncoveredSet m t pref y := by
  intro z hz
  rw [ZTarget, List.mem_toFinset] at hz
  exact (Finset.mem_sort (· ≤ ·)).mp (List.mem_of_mem_take hz)

lemma ZTarget_card (m t : ℕ) (pref : Prefix BlockChoice (bCut t)) (y : ℕ)
    (hcard : Rtarget m t ≤ (uncoveredSet m t pref y).card) :
    (ZTarget m t pref y).card = Rtarget m t := by
  have hnodup : (((uncoveredSet m t pref y).sort (· ≤ ·)).take (Rtarget m t)).Nodup :=
    List.Pairwise.take ((uncoveredSet m t pref y).sort_nodup (· ≤ ·))
  rw [ZTarget, List.toFinset_card_of_nodup hnodup, List.length_take, Finset.length_sort]
  exact Nat.min_eq_left hcard

/-! ### Part 3: Periodicity lower bound and Step 3 uncovered count -/

private lemma card_coprime_Icc_period (a P : ℕ) (hP : 0 < P) :
    ((Finset.Icc (a + 1) (a + P)).filter fun z => Nat.Coprime z P).card = P.totient := by
  rw [Nat.totient]
  refine Finset.card_bij (fun z _ => z % P) ?_ ?_ ?_
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hz ⊢
    refine ⟨Nat.mod_lt z hP, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec]
    exact Nat.coprime_iff_gcd_eq_one.mp hz.2.symm
  · intro z₁ hz₁ z₂ hz₂ hmod
    simp only [Finset.mem_filter, Finset.mem_Icc] at hz₁ hz₂
    have hdiv : ∀ x y : ℕ, a + 1 ≤ x → x ≤ y → y ≤ a + P → x % P = y % P → x = y := by
      intro x y hx hxy hy hxy_mod
      have h1 : x = P * (x / P) + x % P := (Nat.div_add_mod x P).symm
      have h2 : y = P * (y / P) + y % P := (Nat.div_add_mod y P).symm
      have hdiff : y - x = P * (y / P - x / P) := by
        rw [Nat.mul_sub]
        omega
      have hlt : y - x < P := by omega
      have hq : y / P - x / P = 0 := by
        by_contra hne
        have : P * 1 ≤ P * (y / P - x / P) := Nat.mul_le_mul_left P (by omega)
        omega
      rw [hq, mul_zero] at hdiff
      omega
    rcases le_total z₁ z₂ with hle | hle
    · exact hdiv z₁ z₂ hz₁.1.1 hle hz₂.1.2 hmod
    · exact (hdiv z₂ z₁ hz₂.1.1 hle hz₁.1.2 hmod.symm).symm
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range] at hr
    set d : ℕ := (r + P - (a + 1) % P) % P with hd_def
    have hd_lt : d < P := Nat.mod_lt _ hP
    have hmod_eq : (a + 1 + d) % P = r := by
      have h1 : (a + 1) % P < P := Nat.mod_lt _ hP
      have hstep : (a + 1 + (r + P - (a + 1) % P) % P) % P =
          ((a + 1) % P + (r + P - (a + 1) % P)) % P := by
        simp [Nat.add_mod]
      calc
        (a + 1 + d) % P = ((a + 1) % P + (r + P - (a + 1) % P)) % P := hstep
        _ = (r + P) % P := by congr 1; omega
        _ = r % P := Nat.add_mod_right r P
        _ = r := Nat.mod_eq_of_lt hr.1
    refine ⟨a + 1 + d, ?_, hmod_eq⟩
    simp only [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod_eq, Nat.gcd_comm]
    exact Nat.coprime_iff_gcd_eq_one.mp hr.2

private lemma card_coprime_Icc_ge (y L P : ℕ) (hP : 0 < P) :
    (L / P) * P.totient ≤ ((Finset.Icc (y + 1) (y + L)).filter fun z => Nat.Coprime z P).card := by
  set q := L / P
  let blk : ℕ → Finset ℕ := fun j =>
    (Finset.Icc (y + j * P + 1) (y + j * P + P)).filter fun z => Nat.Coprime z P
  have hsub : (Finset.range q).biUnion blk ⊆
      (Finset.Icc (y + 1) (y + L)).filter fun z => Nat.Coprime z P := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    rcases hz with ⟨j, hj, hzj⟩
    rw [Finset.mem_range] at hj
    simp only [blk, Finset.mem_filter, Finset.mem_Icc] at hzj ⊢
    have hmul : (j + 1) * P ≤ q * P := Nat.mul_le_mul_right P hj
    have hqP : q * P ≤ L := Nat.div_mul_le_self L P
    refine ⟨⟨by omega, ?_⟩, hzj.2⟩
    have : j * P + P = (j + 1) * P := by ring
    omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range q) : Set ℕ) blk := by
    intro j₁ _ j₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    simp only [blk, Finset.mem_filter, Finset.mem_Icc] at hz₁ hz₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (j₁ + 1) * P ≤ j₂ * P := Nat.mul_le_mul_right P hlt
      have : j₁ * P + P = (j₁ + 1) * P := by ring
      omega
    · have : (j₂ + 1) * P ≤ j₁ * P := Nat.mul_le_mul_right P hgt
      have : j₂ * P + P = (j₂ + 1) * P := by ring
      omega
  calc
    (L / P) * P.totient = ∑ _j ∈ Finset.range q, P.totient := by simp [q]
    _ = ∑ j ∈ Finset.range q, (blk j).card := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (card_coprime_Icc_period (y + j * P) P hP).symm
    _ = ((Finset.range q).biUnion blk).card := (Finset.card_biUnion hdisj).symm
    _ ≤ ((Finset.Icc (y + 1) (y + L)).filter fun z => Nat.Coprime z P).card :=
      Finset.card_le_card hsub

private lemma card_dvd_Icc_le (y L d : ℕ) (hd : 0 < d) :
    ((Finset.Icc (y + 1) (y + L)).filter fun z => d ∣ z).card ≤ L / d + 1 := by
  have hle : ((Finset.Icc (y + 1) (y + L)).filter fun z => d ∣ z).card ≤
      (Finset.range (L / d + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun z => z / d - (y / d + 1)) ?_ ?_
    · intro z hz
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range] at hz ⊢
      rcases hz.2 with ⟨k, rfl⟩
      have hk_div : d * k / d = k := Nat.mul_div_right k hd
      rw [hk_div]
      have hy_lt : y / d < k := by
        by_contra hle
        have hle' : k ≤ y / d := Nat.le_of_not_lt hle
        have : d * k ≤ d * (y / d) := Nat.mul_le_mul_left d hle'
        have : d * (y / d) ≤ y := Nat.mul_div_le y d
        omega
      have hhi : d * k < d * (y / d + L / d + 2) := by
        have h1 : y < d * (y / d + 1) := by
          rw [mul_add, mul_one]; exact Nat.lt_mul_div_succ y hd
        have h2 : L < d * (L / d + 1) := by
          rw [mul_add, mul_one]; exact Nat.lt_mul_div_succ L hd
        have h3 : d * (y / d + 1) + d * (L / d + 1) = d * (y / d + L / d + 2) := by ring
        omega
      have hk_le : k < y / d + L / d + 2 := (Nat.mul_lt_mul_left hd).mp hhi
      omega
    · intro z₁ hz₁ z₂ hz₂ heq
      dsimp only at heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hz₁ hz₂
      rcases hz₁.2 with ⟨k₁, rfl⟩
      rcases hz₂.2 with ⟨k₂, rfl⟩
      have hk1 : d * k₁ / d = k₁ := Nat.mul_div_right k₁ hd
      have hk2 : d * k₂ / d = k₂ := Nat.mul_div_right k₂ hd
      rw [hk1, hk2] at heq
      have hlt1 : y / d < k₁ := by
        by_contra h
        have h' : k₁ ≤ y / d := Nat.le_of_not_lt h
        have := Nat.mul_le_mul_left d h'
        have := Nat.mul_div_le y d
        omega
      have hlt2 : y / d < k₂ := by
        by_contra h
        have h' : k₂ ≤ y / d := Nat.le_of_not_lt h
        have := Nat.mul_le_mul_left d h'
        have := Nat.mul_div_le y d
        omega
      have : k₁ = k₂ := by omega
      rw [this]
  simpa using hle

/-- Elementary exponential-beats-polynomial helper: for any `A, d : ℕ`, eventually `A * k ^ d ≤ 16 ^ k`. -/
lemma exists_mul_pow_le_sixteen_pow (A d : ℕ) :
    ∃ K : ℕ, ∀ k ≥ K, A * k ^ d ≤ 16 ^ k := by
  have htend := tendsto_pow_const_div_const_pow_of_one_lt d (r := (16 : ℝ)) (by norm_num)
  have hev : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ d / (16 : ℝ) ^ k < (1 / ((A + 1 : ℕ) : ℝ)) :=
    (tendsto_order.mp htend).2 _ (by positivity)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨K, hK⟩ := hev
  refine ⟨K, fun k hk => ?_⟩
  have hlt := hK k hk
  have h16_pos : (0 : ℝ) < (16 : ℝ) ^ k := by positivity
  have hA_pos : (0 : ℝ) < ((A + 1 : ℕ) : ℝ) := by positivity
  rw [div_lt_div_iff₀ h16_pos hA_pos, one_mul] at hlt
  have hreal : (A : ℝ) * (k : ℝ) ^ d ≤ (16 : ℝ) ^ k := by
    have : (A : ℝ) ≤ ((A + 1 : ℕ) : ℝ) := by push_cast; linarith
    have hkd : (0 : ℝ) ≤ (k : ℝ) ^ d := by positivity
    nlinarith
  exact_mod_cast hreal

/-- Step 3: For every accuracy index `m`, there is a deterministic threshold `t₁ m` such that for
all `t ≥ t₁ m`, all prefixes `pref`, and all `y : ℕ`, at least `Rtarget m t` integers in
`[y + 1, y + L]` avoid all primes in blocks `< bCut t`. -/
theorem exists_uncovered_card_ge (m : ℕ) :
    ∃ t₁ : ℕ, 10 * (m + 1) ≤ t₁ ∧
      ∀ t ≥ t₁, ∀ (pref : Prefix BlockChoice (bCut t)) (y : ℕ),
        Rtarget m t ≤ (uncoveredSet m t pref y).card := by
  -- 1. Tail sum of `∑ 1 / B i` becomes `< 1 / (60 * (m + 1))`
  have htail : ∀ᶠ s : ℕ in atTop,
      (∑' i : ℕ, (1 / (B i : ℝ))) - ∑ i ∈ Finset.range s, (1 / (B i : ℝ)) <
      1 / (60 * (m + 1 : ℝ)) := by
    have ht := summable_one_div_B.hasSum.tendsto_sum_nat
    have hsub : Tendsto (fun s => (∑' i : ℕ, (1 / (B i : ℝ))) -
        ∑ i ∈ Finset.range s, (1 / (B i : ℝ))) atTop (nhds 0) := by
      have h0 := (tendsto_const_nhds (x := ∑' i : ℕ, (1 / (B i : ℝ)))).sub ht
      simpa only [sub_self] using h0
    exact (tendsto_order.mp hsub).2 _ (by positivity)
  have htail_t : ∀ᶠ t : ℕ in atTop,
      (∑' i : ℕ, (1 / (B i : ℝ))) - ∑ i ∈ Finset.range (sIdx m t), (1 / (B i : ℝ)) <
      1 / (60 * (m + 1 : ℝ)) :=
    (tendsto_sIdx m).eventually htail
  -- 2. `blockStart (bCut t) + 2 ≤ t / (10 * (m + 1))` for large `t`
  obtain ⟨K0, hK0⟩ := exists_mul_pow_le_sixteen_pow (30 * (m + 1)) 2
  have hblk_ev : ∀ᶠ t : ℕ in atTop,
      ((blockStart (bCut t) : ℝ) + 2) ≤ (t : ℝ) / (10 * (m + 1 : ℝ)) := by
    let T0 := max (10 * (m + 1) * (blockStart (K0 + 8) + 2)) 1
    filter_upwards [eventually_ge_atTop T0] with t ht
    have ht1 : 1 ≤ t := le_trans (le_max_right _ _) ht
    by_cases hbig : K0 + 8 ≤ bCut t
    · have h16_le : 16 ^ (bCut t) ≤ 3 * t :=
        Nat.pow_log_le_self 16 (by omega : 3 * t ≠ 0)
      have hpow := hK0 (bCut t) (by omega)
      have hbs : blockStart (bCut t) + 2 ≤ (bCut t) ^ 2 := by
        have h2 := two_mul_blockStart (bCut t)
        have hge8 : 8 ≤ bCut t := by omega
        nlinarith
      have hnat : 10 * (m + 1) * (blockStart (bCut t) + 2) ≤ t := by
        have hmul : 30 * (m + 1) * (blockStart (bCut t) + 2) ≤ 3 * t :=
          le_trans (Nat.mul_le_mul_left _ hbs) (le_trans hpow h16_le)
        have : 30 * (m + 1) * (blockStart (bCut t) + 2) =
            3 * (10 * (m + 1) * (blockStart (bCut t) + 2)) := by ring
        omega
      rw [le_div_iff₀ (by positivity)]
      have hreal : ((10 * (m + 1) * (blockStart (bCut t) + 2) : ℕ) : ℝ) ≤ (t : ℝ) := by
        exact_mod_cast hnat
      push_cast at hreal
      linarith
    · have hlt : bCut t < K0 + 8 := Nat.lt_of_not_ge hbig
      have hbs : blockStart (bCut t) ≤ blockStart (K0 + 8) := blockStart_mono (le_of_lt hlt)
      have ht_ge : 10 * (m + 1) * (blockStart (K0 + 8) + 2) ≤ t :=
        le_trans (le_max_left _ _) ht
      have hnat : 10 * (m + 1) * (blockStart (bCut t) + 2) ≤ t :=
        le_trans (Nat.mul_le_mul_left _ (by omega)) ht_ge
      rw [le_div_iff₀ (by positivity)]
      have hreal : ((10 * (m + 1) * (blockStart (bCut t) + 2) : ℕ) : ℝ) ≤ (t : ℝ) := by
        exact_mod_cast hnat
      push_cast at hreal
      linarith
  have hall : ∀ᶠ t : ℕ in atTop,
      10 * (m + 1) ≤ t ∧
      ((∑' i : ℕ, (1 / (B i : ℝ))) - ∑ i ∈ Finset.range (sIdx m t), (1 / (B i : ℝ)) <
        1 / (60 * (m + 1 : ℝ))) ∧
      ((blockStart (bCut t) : ℝ) + 2 ≤ (t : ℝ) / (10 * (m + 1 : ℝ))) :=
    (eventually_ge_atTop (10 * (m + 1))).and (htail_t.and hblk_ev)
  rw [Filter.eventually_atTop] at hall
  obtain ⟨t₁, ht₁⟩ := hall
  refine ⟨t₁, (ht₁ t₁ le_rfl).1, fun t ht pref y => ?_⟩
  obtain ⟨ht10, htail_bd, hblk_bd⟩ := ht₁ t ht
  set L := LPref m t pref
  set P := PsPref m t pref
  set D0 := D0Pref m t pref
  set s := sIdx m t
  set N := blockStart (bCut t)
  have hP_pos : 0 < P := PsPref_pos m t pref
  have hD0_pos : 0 < D0 := lt_of_lt_of_le (by norm_num) (half_le_D0Pref m t pref)
  have hD0_le1 : D0 ≤ 1 := D0Pref_le_one m t pref
  let Ssmall : Finset ℕ := (Finset.Icc (y + 1) (y + L)).filter fun z => Nat.Coprime z P
  have hs_le_N : s ≤ N := by
    by_cases hs0 : s = 0
    · omega
    · have hlt := blockOf_lt_bCut_of_lt_sIdx m t (s - 1) (by omega)
      have := blockOf_lt_iff.mp hlt
      omega
  let Smed : Finset ℕ := (Finset.Ico s N).biUnion fun i =>
    (Finset.Icc (y + 1) (y + L)).filter fun z => uPref pref i ∣ z
  have hcover : Ssmall ⊆ uncoveredSet m t pref y ∪ Smed := by
    intro z hz
    simp only [Ssmall, Finset.mem_filter] at hz
    by_cases hunc : z ∈ uncoveredSet m t pref y
    · exact Finset.mem_union_left _ hunc
    · refine Finset.mem_union_right _ ?_
      simp only [uncoveredSet, Finset.mem_filter] at hunc
      have hnot : ¬ ∀ b : Fin (bCut t), ∀ p ∈ (pref b).1, ¬ p ∣ z := fun h => hunc ⟨hz.1, h⟩
      push Not at hnot
      rcases hnot with ⟨b, p, hp, hdvd⟩
      let U : ∀ k : ℕ, BlockChoice k := fun k =>
        if h : k < bCut t then pref ⟨k, h⟩ else Classical.arbitrary (BlockChoice k)
      have hpU : p ∈ (U b.1).1 := by simp [U, b.2, hp]
      obtain ⟨i, hbi, hpi⟩ := (mem_block_iff_exists_seqOf U b.1 p).mp hpU
      have hi_lt_N : i < N := blockOf_lt_iff.mp (hbi ▸ b.2)
      have hui : uPref pref i = p := by
        have hlti : blockOf i < bCut t := hbi ▸ b.2
        rw [uPref_eq_seqOfPref _ _ hlti]
        have : seqOfPref pref i hlti = seqOf U i := by
          simp [seqOfPref, seqOf, U, hlti]
        rw [this, hpi]
      have hs_le_i : s ≤ i := by
        by_contra hlt_s
        have hlt_s' : i < s := Nat.lt_of_not_ge hlt_s
        have hdvd_P : uPref pref i ∣ P := Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hlt_s')
        have hcop_u : Nat.Coprime z (uPref pref i) := hz.2.coprime_dvd_right hdvd_P
        have h1 : uPref pref i ∣ Nat.gcd z (uPref pref i) := Nat.dvd_gcd (hui ▸ hdvd) dvd_rfl
        rw [hcop_u.gcd_eq_one] at h1
        have hprime : (uPref pref i).Prime := by
          rw [uPref_eq_seqOfPref _ _ (hbi ▸ b.2)]
          exact seqOfPref_prime pref i (hbi ▸ b.2)
        exact hprime.ne_one (Nat.dvd_one.mp h1)
      rw [Finset.mem_biUnion]
      refine ⟨i, Finset.mem_Ico.mpr ⟨hs_le_i, hi_lt_N⟩, ?_⟩
      simp only [Finset.mem_filter]
      exact ⟨hz.1, hui ▸ hdvd⟩
  have hcard_union : Ssmall.card ≤ (uncoveredSet m t pref y).card + Smed.card :=
    le_trans (Finset.card_le_card hcover) (Finset.card_union_le _ _)
  have hSsmall_low : ((L : ℝ) - (P : ℝ)) * D0 ≤ (Ssmall.card : ℝ) := by
    have hnat := card_coprime_Icc_ge y L P hP_pos
    have hreal : ((L / P : ℕ) : ℝ) * (P.totient : ℝ) ≤ (Ssmall.card : ℝ) := by exact_mod_cast hnat
    rw [totient_PsPref m t pref] at hreal
    have hdiv_ge : (L : ℝ) - (P : ℝ) ≤ ((L / P : ℕ) : ℝ) * (P : ℝ) := by
      have hnat2 : L < (L / P + 1) * P := by
        rw [add_mul, one_mul, mul_comm (L / P) P]
        exact Nat.lt_mul_div_succ L hP_pos
      have hreal2 : (L : ℝ) < (((L / P : ℕ) : ℝ) + 1) * (P : ℝ) := by exact_mod_cast hnat2
      linarith
    calc
      ((L : ℝ) - (P : ℝ)) * D0 ≤ (((L / P : ℕ) : ℝ) * (P : ℝ)) * D0 :=
        mul_le_mul_of_nonneg_right hdiv_ge hD0_pos.le
      _ = ((L / P : ℕ) : ℝ) * ((P : ℝ) * D0) := by ring
      _ ≤ (Ssmall.card : ℝ) := hreal
  have hSmed_up : (Smed.card : ℝ) ≤
      (3 * (t : ℝ)) * ((∑' i : ℕ, (1 / (B i : ℝ))) - ∑ i ∈ Finset.range s, (1 / (B i : ℝ))) +
      (N : ℝ) := by
    have hbiU : Smed.card ≤ ∑ i ∈ Finset.Ico s N, (L / uPref pref i + 1) := by
      refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun i hi => ?_)
      have hbi : blockOf i < bCut t := blockOf_lt_iff.mpr (Finset.mem_Ico.mp hi).2
      have hpos : 0 < uPref pref i := by
        rw [uPref_eq_seqOfPref _ _ hbi]
        exact (seqOfPref_prime pref i hbi).pos
      exact card_dvd_Icc_le y L (uPref pref i) hpos
    have hbiU_real : (Smed.card : ℝ) ≤ ∑ i ∈ Finset.Ico s N, ((L / uPref pref i : ℕ) + 1 : ℝ) := by
      have h := (Nat.cast_le (α := ℝ)).mpr hbiU
      simpa only [Nat.cast_sum, Nat.cast_add, Nat.cast_one] using h
    have hreal : (Smed.card : ℝ) ≤
        ∑ i ∈ Finset.Ico s N, ((L : ℝ) / (B i : ℝ) + 1) := by
      refine le_trans hbiU_real (Finset.sum_le_sum fun i hi => ?_)
      have hbi : blockOf i < bCut t := blockOf_lt_iff.mpr (Finset.mem_Ico.mp hi).2
      have hBu : (B i : ℝ) ≤ (uPref pref i : ℝ) := by
        rw [uPref_eq_seqOfPref _ _ hbi]
        exact_mod_cast B_le_seqOfPref pref i hbi
      have hBpos : (0 : ℝ) < (B i : ℝ) := by exact_mod_cast B_pos i
      have hdiv_le : ((L / uPref pref i : ℕ) : ℝ) ≤ (L : ℝ) / (uPref pref i : ℝ) :=
        Nat.cast_div_le
      have hdiv_le2 : (L : ℝ) / (uPref pref i : ℝ) ≤ (L : ℝ) / (B i : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hBpos hBu
      linarith
    have hL_le : (L : ℝ) ≤ 3 * (t : ℝ) := by exact_mod_cast LPref_le_three_mul m t pref
    have hsum_Ico :
        ∑ i ∈ Finset.Ico s N, (1 / (B i : ℝ)) ≤
        (∑' i : ℕ, (1 / (B i : ℝ))) - ∑ i ∈ Finset.range s, (1 / (B i : ℝ)) := by
      have hsplit : ∑ i ∈ Finset.range N, (1 / (B i : ℝ)) =
          ∑ i ∈ Finset.range s, (1 / (B i : ℝ)) + ∑ i ∈ Finset.Ico s N, (1 / (B i : ℝ)) := by
        rw [Finset.sum_range_add_sum_Ico _ hs_le_N]
      have htsum := summable_one_div_B.sum_le_tsum (Finset.range N) fun _ _ => by positivity
      linarith
    calc
      (Smed.card : ℝ) ≤ ∑ i ∈ Finset.Ico s N, ((L : ℝ) / (B i : ℝ) + 1) := hreal
      _ = (L : ℝ) * (∑ i ∈ Finset.Ico s N, (1 / (B i : ℝ))) + ((N - s : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one,
          Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_one_div]
      _ ≤ (3 * (t : ℝ)) * ((∑' i : ℕ, (1 / (B i : ℝ))) - ∑ i ∈ Finset.range s, (1 / (B i : ℝ))) +
          (N : ℝ) := by
        have h1 : (L : ℝ) * (∑ i ∈ Finset.Ico s N, (1 / (B i : ℝ))) ≤
            (3 * (t : ℝ)) * ((∑' i : ℕ, (1 / (B i : ℝ))) - ∑ i ∈ Finset.range s, (1 / (B i : ℝ))) :=
          mul_le_mul hL_le hsum_Ico (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
        have h2 : ((N - s : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N s
        linarith
  have hL_low : (1 + 1 / (2 * (m + 1 : ℝ))) * (t : ℝ) / D0 - 1 < (L : ℝ) := by
    have hfl := Nat.lt_floor_add_one ((1 + 1 / (2 * (m + 1 : ℝ))) * (t : ℝ) / D0)
    change (1 + 1 / (2 * (m + 1 : ℝ))) * (t : ℝ) / D0 < (L : ℝ) + 1 at hfl
    linarith
  have hLD0_low : (1 + 1 / (2 * (m + 1 : ℝ))) * (t : ℝ) - D0 < (L : ℝ) * D0 := by
    have hmul := mul_lt_mul_of_pos_right hL_low hD0_pos
    rw [sub_mul, div_mul_cancel₀ _ hD0_pos.ne', one_mul] at hmul
    exact hmul
  have hP_le : (P : ℝ) ≤ (t : ℝ) / (10 * (m + 1 : ℝ)) := by
    have h1 := PsPref_le m t pref ht10
    have h2 : (P : ℝ) ≤ ((t / (10 * (m + 1)) : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : ((t / (10 * (m + 1)) : ℕ) : ℝ) ≤ (t : ℝ) / ((10 * (m + 1) : ℕ) : ℝ) :=
      Nat.cast_div_le
    have h4 : ((10 * (m + 1) : ℕ) : ℝ) = 10 * (m + 1 : ℝ) := by push_cast; ring
    linarith [h4 ▸ h3]
  have hPD0_le : (P : ℝ) * D0 ≤ (t : ℝ) / (10 * (m + 1 : ℝ)) := by
    nlinarith [hP_le, hD0_le1]
  have htail_mul :
      (3 * (t : ℝ)) * ((∑' i : ℕ, (1 / (B i : ℝ))) - ∑ i ∈ Finset.range s, (1 / (B i : ℝ))) ≤
      (t : ℝ) / (20 * (m + 1 : ℝ)) := by
    have h := mul_le_mul_of_nonneg_left htail_bd.le (by positivity : (0 : ℝ) ≤ 3 * (t : ℝ))
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have heq : 3 * (t : ℝ) * (1 / (60 * (m + 1 : ℝ))) = (t : ℝ) / (20 * (m + 1 : ℝ)) := by
      field_simp [hm_pos.ne']; ring
    linarith
  have hR_up : (Rtarget m t : ℝ) ≤ (1 + 1 / (4 * (m + 1 : ℝ))) * (t : ℝ) + 1 := by
    simp only [Rtarget, Nat.cast_add, Nat.cast_one]
    have h1 : ((t / (4 * (m + 1)) : ℕ) : ℝ) ≤ (t : ℝ) / ((4 * (m + 1) : ℕ) : ℝ) :=
      Nat.cast_div_le
    have h2 : ((4 * (m + 1) : ℕ) : ℝ) = 4 * (m + 1 : ℝ) := by push_cast; ring
    rw [h2] at h1
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have heq : (1 + 1 / (4 * (m + 1 : ℝ))) * (t : ℝ) = (t : ℝ) + (t : ℝ) / (4 * (m + 1 : ℝ)) := by
      field_simp [hm_pos.ne']
    linarith
  have hcard_real : (Ssmall.card : ℝ) ≤ ((uncoveredSet m t pref y).card : ℝ) + (Smed.card : ℝ) := by
    exact_mod_cast hcard_union
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hmargin_eq :
      (1 + 1 / (2 * (m + 1 : ℝ))) * (t : ℝ) - (t : ℝ) / (10 * (m + 1 : ℝ)) -
      (t : ℝ) / (20 * (m + 1 : ℝ)) - (t : ℝ) / (10 * (m + 1 : ℝ)) =
      (1 + 1 / (4 * (m + 1 : ℝ))) * (t : ℝ) := by
    field_simp [hm_pos.ne']
    ring
  have hfinal_real : (Rtarget m t : ℝ) ≤ ((uncoveredSet m t pref y).card : ℝ) := by
    linarith [hSsmall_low, hSmed_up, hLD0_low, hPD0_le, htail_mul, hblk_bd, hR_up, hcard_real,
      hD0_le1, hmargin_eq]
  exact_mod_cast hfinal_real

/-! ### Part 4: The bad event `BadEvent m t` and its deterministic consequence -/

/-- The bad event at scale `(m, t)` (horizon `bMax t`): some `y ∈ [1, X t)` has every
`z ∈ ZTarget m t pref y` divisible by some prime chosen in blocks `bCut t ≤ b < bMax t`. -/
def BadEvent (m t : ℕ) (full : Prefix BlockChoice (bMax t)) : Prop :=
  ∃ y ∈ Finset.Ico 1 (X t),
    ∀ z ∈ ZTarget m t (restrictPrefix (bCut_le_bMax t) full) y,
      ∃ b : Fin (bMax t - bCut t),
        ∃ p ∈ (full ⟨bCut t + b.1, by omega⟩).1, p ∣ z

noncomputable instance instDecidablePredBadEvent (m t : ℕ) : DecidablePred (BadEvent m t) :=
  Classical.decPred _

/-- If `BadEvent m t` fails for `U`, then every `y ∈ [1, X t)` has an element `z ∈ ASet (seqOf U)`
in `[y + 1, y + LPref]`. -/
theorem exists_ASet_of_not_BadEvent (U : ∀ b : ℕ, BlockChoice b) (m t : ℕ)
    (hnot : ¬ BadEvent m t (fullRestrict U (bMax t)))
    {y : ℕ} (hy1 : 1 ≤ y) (hyX : y < X t) :
    ∃ z ∈ ASet (seqOf U), y + 1 ≤ z ∧ z ≤ y + LPref m t (fullRestrict U (bCut t)) := by
  have hy_mem : y ∈ Finset.Ico 1 (X t) := Finset.mem_Ico.mpr ⟨hy1, hyX⟩
  have hrest : restrictPrefix (bCut_le_bMax t) (fullRestrict U (bMax t)) =
      fullRestrict U (bCut t) := rfl
  simp only [BadEvent, hrest] at hnot
  push Not at hnot
  obtain ⟨z, hzZ, hno_mid⟩ := hnot y hy_mem
  have hz_unc : z ∈ uncoveredSet m t (fullRestrict U (bCut t)) y :=
    ZTarget_subset m t _ y hzZ
  simp only [uncoveredSet, Finset.mem_filter, Finset.mem_Icc] at hz_unc
  refine ⟨z, ?_, hz_unc.1.1, hz_unc.1.2⟩
  rw [mem_ASet_seqOf_iff]
  intro b p hp hdvd
  by_cases hb1 : b < bCut t
  · exact hz_unc.2 ⟨b, hb1⟩ p hp hdvd
  · by_cases hb2 : b < bMax t
    · have hb1' : bCut t ≤ b := Nat.le_of_not_lt hb1
      have hfin : b - bCut t < bMax t - bCut t := by omega
      have hsum : bCut t + (b - bCut t) = b := by omega
      have hp' : p ∈ (fullRestrict U (bMax t) ⟨bCut t + (b - bCut t), by omega⟩).1 := by
        change p ∈ (U (bCut t + (b - bCut t))).1
        rwa [hsum]
      exact hno_mid ⟨b - bCut t, hfin⟩ p hp' hdvd
    · have hb2' : bMax t ≤ b := Nat.le_of_not_lt hb2
      have hp_lo : 16 ^ (b + 4) ≤ p :=
        (mem_primePool.mp ((U b).subset_primePool hp)).1
      have h2X_lt : 2 * X t < 16 ^ (b + 4) := two_mul_X_lt_sixteen_pow t b hb2'
      have hL_le : LPref m t (fullRestrict U (bCut t)) ≤ 3 * t :=
        LPref_le_three_mul m t _
      have h3t_lt : 3 * t < X t := three_mul_lt_X t
      have hz_lt : z < 2 * X t := by omega
      have hp_le_z : p ≤ z := Nat.le_of_dvd (by omega) hdvd
      omega

/-! ### Part 5: Conditional probability ratio bound and asymptotic dominance -/

lemma divPool_disjoint {t b y L z₁ z₂ : ℕ} (hb : bCut t ≤ b) (hL : L ≤ 3 * t)
    (hz₁ : z₁ ∈ Finset.Icc (y + 1) (y + L)) (hz₂ : z₂ ∈ Finset.Icc (y + 1) (y + L))
    (hne : z₁ ≠ z₂) :
    Disjoint (divPool b z₁) (divPool b z₂) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  simp only [divPool, Finset.mem_filter] at hp₁ hp₂
  simp only [Finset.mem_Icc] at hz₁ hz₂
  have hp_lo : 16 ^ (b + 4) ≤ p := (mem_primePool.mp hp₁.1).1
  have h3t_lt : 3 * t < 16 ^ (b + 4) := three_mul_lt_sixteen_pow t b hb
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hdvd : p ∣ z₂ - z₁ := Nat.dvd_sub hp₂.2 hp₁.2
    have hle : p ≤ z₂ - z₁ := Nat.le_of_dvd (by omega) hdvd
    omega
  · have hdvd : p ∣ z₁ - z₂ := Nat.dvd_sub hp₁.2 hp₂.2
    have hle : p ≤ z₁ - z₂ := Nat.le_of_dvd (by omega) hdvd
    omega

lemma divPool_card_bound {t b z : ℕ} (hz1 : 1 ≤ z) (hz2 : z < 2 * X t) :
    (b + 4) * (divPool b z).card ≤ Hbound t := by
  have hdvd : (∏ p ∈ divPool b z, p) ∣ z :=
    prod_primes_dvd_of_subset
      (fun p hp => (mem_primePool.mp (Finset.mem_filter.mp hp).1).2.2)
      (fun p hp => (Finset.mem_filter.mp hp).2)
  have hprod_le : ∏ p ∈ divPool b z, p ≤ z := Nat.le_of_dvd (by omega) hdvd
  have hpow_le : 16 ^ ((b + 4) * (divPool b z).card) ≤ ∏ p ∈ divPool b z, p := by
    rw [pow_mul]
    calc
      (16 ^ (b + 4)) ^ (divPool b z).card = ∏ _p ∈ divPool b z, 16 ^ (b + 4) := by simp
      _ ≤ ∏ p ∈ divPool b z, p :=
        Finset.prod_le_prod fun p hp => (mem_primePool.mp (Finset.mem_filter.mp hp).1).1
  have hlt : 16 ^ ((b + 4) * (divPool b z).card) < 16 ^ Hbound t :=
    lt_of_le_of_lt (le_trans hpow_le hprod_le) (lt_trans hz2 (two_mul_X_lt_Hbound t))
  have hexp : (b + 4) * (divPool b z).card < Hbound t :=
    (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 16)).mp hlt
  omega

private lemma appendPrefix_add {α : ℕ → Type*} {k H : ℕ} (hk : k ≤ H)
    (pref : Prefix α k) (ext : ∀ b : Fin (H - k), α (k + b.1)) (j : Fin (H - k)) :
    appendPrefix hk pref ext ⟨k + j.1, by omega⟩ = ext j := by
  simp only [appendPrefix, show ¬ (k + j.1 < k) by omega, ↓reduceDIte]
  have hfin : (⟨k + j.1 - k, by omega⟩ : Fin (H - k)) = j := Fin.ext (by simp)
  have hheq : HEq (ext ⟨k + j.1 - k, by omega⟩) (ext j) := by rw [hfin]
  exact eq_of_heq ((cast_heq _ _).trans hheq)

private lemma restrictPrefix_appendPrefix {α : ℕ → Type*} {k H : ℕ} (hk : k ≤ H)
    (pref : Prefix α k) (ext : ∀ b : Fin (H - k), α (k + b.1)) :
    restrictPrefix hk (appendPrefix hk pref ext) = pref := by
  funext b
  simp [restrictPrefix, appendPrefix, b.2]

private lemma card_filter_pi {ι : Type*} [Fintype ι] [DecidableEq ι]
    {β : ι → Type*} [∀ i, Fintype (β i)]
    (P : (i : ι) → β i → Prop) [∀ i, DecidablePred (P i)] :
    (Finset.univ.filter fun f : ∀ i, β i => ∀ i, P i (f i)).card =
    ∏ i : ι, (Finset.univ.filter fun x : β i => P i x).card := by
  have hbij :
      (Finset.univ.filter fun f : ∀ i, β i => ∀ i, P i (f i)).card =
      Fintype.card (∀ i : ι, { x : β i // P i x }) := by
    rw [← Finset.card_univ]
    refine Finset.card_bij
      (fun f hf i => ⟨f i, (Finset.mem_filter.mp hf).2 i⟩) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ _ f₂ _ h
      funext i
      exact congrArg Subtype.val (congrFun h i)
    · intro g _
      exact ⟨fun i => (g i).1,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => (g i).2⟩, rfl⟩
  rw [hbij, Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.card_subtype]

/-- Explicit ratio bound on `condProb (bMax t) (BadEvent m t) (bCut t) pref`. -/
private lemma condProb_BadEvent_le_ratio (m t : ℕ) (pref : Prefix BlockChoice (bCut t))
    (hunc : ∀ y : ℕ, Rtarget m t ≤ (uncoveredSet m t pref y).card) :
    condProb (bMax t) (BadEvent m t) (bCut t) pref ≤
    (X t : ℝ) * ((Rtarget m t).factorial : ℝ) * ((4 * (Hbound t : ℝ)) ^ Rtarget m t) *
      (16 : ℝ) ^ blockLevel (Rtarget m t - 1) /
      (∏ i ∈ Finset.range (Rtarget m t), (B i : ℝ)) := by
  classical
  set R := Rtarget m t
  set I := Finset.Ico (bCut t) (bMax t)
  set K := blockLevel (R - 1)
  have hR_pos : 1 ≤ R := by simp [R, Rtarget]
  have hcut_le : bCut t ≤ bMax t := bCut_le_bMax t
  unfold condProb
  rw [dite_eq_left_of_eq_true (eq_true hcut_le)]
  let Ext := ∀ j : Fin (bMax t - bCut t), BlockChoice (bCut t + j.1)
  have hExt_pos : (0 : ℝ) < (Fintype.card Ext : ℝ) := by exact_mod_cast Fintype.card_pos
  let BadY (y : ℕ) : Finset Ext :=
    Finset.univ.filter fun ext : Ext =>
      ∀ z ∈ ZTarget m t pref y,
        ∃ j : Fin (bMax t - bCut t), ((ext j).1 ∩ divPool (bCut t + j.1) z).Nonempty
  have hsub_y :
      (Finset.univ.filter fun ext : Ext =>
        BadEvent m t (appendPrefix hcut_le pref ext)) ⊆
      (Finset.Ico 1 (X t)).biUnion BadY := by
    intro ext hext
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, BadEvent,
      restrictPrefix_appendPrefix] at hext
    rcases hext with ⟨y, hy, hcov⟩
    rw [Finset.mem_biUnion]
    refine ⟨y, hy, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun z hz => ?_⟩⟩
    rcases hcov z hz with ⟨j, p, hp, hdvd⟩
    rw [appendPrefix_add] at hp
    refine ⟨j, p, Finset.mem_inter.mpr ⟨hp, ?_⟩⟩
    exact Finset.mem_filter.mpr ⟨(ext j).subset_primePool hp, hdvd⟩
  have hBadY_bound : ∀ y ∈ Finset.Ico 1 (X t),
      ((BadY y).card : ℝ) / (Fintype.card Ext : ℝ) ≤
      (R.factorial : ℝ) * ((4 * (Hbound t : ℝ)) ^ R) * (16 : ℝ) ^ K /
        (∏ i ∈ Finset.range R, (B i : ℝ)) := by
    intro y hy
    rw [Finset.mem_Ico] at hy
    set Z := ZTarget m t pref y
    have hZcard : Z.card = R := ZTarget_card m t pref y (hunc y)
    let HitF (f : Z → I) : Finset Ext :=
      Finset.univ.filter fun ext : Ext =>
        ∀ j : Fin (bMax t - bCut t),
          ∀ z ∈ Z.filter (fun z => ∃ hz : z ∈ Z, (f ⟨z, hz⟩ : ℕ) = bCut t + j.1),
            ((ext j).1 ∩ divPool (bCut t + j.1) z).Nonempty
    have hsub_f : BadY y ⊆ (Finset.univ : Finset (Z → I)).biUnion HitF := by
      intro ext hext
      simp only [BadY, Finset.mem_filter, Finset.mem_univ, true_and] at hext
      let f : Z → I := fun z =>
        let j := (hext z.1 z.2).choose
        ⟨bCut t + j.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩
      rw [Finset.mem_biUnion]
      refine ⟨f, Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j z hz => ?_⟩⟩
      simp only [Finset.mem_filter] at hz
      rcases hz with ⟨hzZ, _, hfj⟩
      have hjeq : (hext z hzZ).choose = j := Fin.ext (by
        change bCut t + (hext z hzZ).choose.1 = bCut t + j.1 at hfj
        omega)
      rw [← hjeq]
      exact (hext z hzZ).choose_spec
    have hHitF_bound : ∀ f : Z → I,
        ((HitF f).card : ℝ) / (Fintype.card Ext : ℝ) ≤
        (2 * (Hbound t : ℝ)) ^ R *
          ∏ b ∈ I,
            (((Finset.univ.filter fun z : Z => (f z : ℕ) = b).card).factorial : ℝ) *
            blockWeight b ((Finset.univ.filter fun z : Z => (f z : ℕ) = b).card) := by
      intro f
      let Jf (j : Fin (bMax t - bCut t)) : Finset ℕ :=
        Z.filter fun z => ∃ hz : z ∈ Z, (f ⟨z, hz⟩ : ℕ) = bCut t + j.1
      have hcard_HitF : (HitF f).card =
          ∏ j : Fin (bMax t - bCut t),
            (Finset.univ.filter fun c : BlockChoice (bCut t + j.1) =>
              ∀ z ∈ Jf j, (c.1 ∩ divPool (bCut t + j.1) z).Nonempty).card := by
        convert card_filter_pi (fun (j : Fin (bMax t - bCut t)) (c : BlockChoice (bCut t + j.1)) =>
          ∀ z ∈ Jf j, (c.1 ∩ divPool (bCut t + j.1) z).Nonempty)
      rw [hcard_HitF, Fintype.card_pi, Nat.cast_prod, Nat.cast_prod, ← Finset.prod_div_distrib]
      have hsingle : ∀ j : Fin (bMax t - bCut t),
          ((Finset.univ.filter fun c : BlockChoice (bCut t + j.1) =>
              ∀ z ∈ Jf j, (c.1 ∩ divPool (bCut t + j.1) z).Nonempty).card : ℝ) /
            (Fintype.card (BlockChoice (bCut t + j.1)) : ℝ) ≤
          (2 * (Hbound t : ℝ)) ^ (Jf j).card *
            (((Jf j).card.factorial : ℝ) * blockWeight (bCut t + j.1) (Jf j).card) := by
        intro j
        have hdisj_j : ∀ z₁ ∈ Jf j, ∀ z₂ ∈ Jf j, z₁ ≠ z₂ →
            Disjoint (divPool (bCut t + j.1) z₁) (divPool (bCut t + j.1) z₂) := by
          intro z₁ hz₁ z₂ hz₂ hne
          have hz₁_Icc : z₁ ∈ Finset.Icc (y + 1) (y + LPref m t pref) :=
            (Finset.mem_filter.mp (ZTarget_subset m t pref y (Finset.mem_filter.mp hz₁).1)).1
          have hz₂_Icc : z₂ ∈ Finset.Icc (y + 1) (y + LPref m t pref) :=
            (Finset.mem_filter.mp (ZTarget_subset m t pref y (Finset.mem_filter.mp hz₂).1)).1
          exact divPool_disjoint (by omega) (LPref_le_three_mul m t pref) hz₁_Icc hz₂_Icc hne
        have hH_j : ∀ z ∈ Jf j, (bCut t + j.1 + 4) * (divPool (bCut t + j.1) z).card ≤ Hbound t := by
          intro z hz
          have hz_Icc : z ∈ Finset.Icc (y + 1) (y + LPref m t pref) :=
            (Finset.mem_filter.mp (ZTarget_subset m t pref y (Finset.mem_filter.mp hz).1)).1
          simp only [Finset.mem_Icc] at hz_Icc
          have hL_le := LPref_le_three_mul m t pref
          have h3t := three_mul_lt_X t
          exact divPool_card_bound (by omega) (by omega)
        have hsb := single_block_hit_prob_le (bCut t + j.1) (Hbound t) (Jf j) hdisj_j hH_j
        refine le_trans hsb (le_of_eq ?_)
        simp only [blockWeight, div_eq_mul_inv, mul_pow]
        ring
      have hprod_le :
          ∏ j : Fin (bMax t - bCut t),
            ((Finset.univ.filter fun c : BlockChoice (bCut t + j.1) =>
                ∀ z ∈ Jf j, (c.1 ∩ divPool (bCut t + j.1) z).Nonempty).card : ℝ) /
              (Fintype.card (BlockChoice (bCut t + j.1)) : ℝ) ≤
          (∏ j : Fin (bMax t - bCut t), (2 * (Hbound t : ℝ)) ^ (Jf j).card) *
          ∏ j : Fin (bMax t - bCut t),
            (((Jf j).card.factorial : ℝ) * blockWeight (bCut t + j.1) (Jf j).card) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod₀ (fun j _ => by positivity) fun j _ => hsingle j
      have hJf_card : ∀ j : Fin (bMax t - bCut t),
          (Jf j).card = (Finset.univ.filter fun z : Z => (f z : ℕ) = bCut t + j.1).card := by
        intro j
        refine Finset.card_bij (fun z hz => ⟨z, (Finset.mem_filter.mp hz).1⟩) ?_ ?_ ?_
        · intro z hz
          rcases (Finset.mem_filter.mp hz).2 with ⟨_, hval⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩
        · intro z₁ _ z₂ _ h
          exact congrArg Subtype.val h
        · intro z hz
          exact ⟨z.1, Finset.mem_filter.mpr ⟨z.2, z.2, (Finset.mem_filter.mp hz).2⟩,
            Subtype.ext rfl⟩
      have hsum_Jf : ∑ j : Fin (bMax t - bCut t), (Jf j).card = R := by
        rw [← hZcard]
        have hmaps_j : ∀ z ∈ (Finset.univ : Finset Z),
            (⟨(f z : ℕ) - bCut t, by
              have := Finset.mem_Ico.mp (f z).2
              omega⟩ : Fin (bMax t - bCut t)) ∈ Finset.univ :=
          fun _ _ => Finset.mem_univ _
        calc
          ∑ j : Fin (bMax t - bCut t), (Jf j).card
              = ∑ j : Fin (bMax t - bCut t),
                  (Finset.univ.filter fun z : Z =>
                    (⟨(f z : ℕ) - bCut t, by
                      have := Finset.mem_Ico.mp (f z).2; omega⟩ : Fin (bMax t - bCut t)) = j).card := by
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [hJf_card j]
                congr 1
                ext z
                have hzI := Finset.mem_Ico.mp (f z).2
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
                omega
          _ = (Finset.univ : Finset Z).card := by
                rw [Finset.card_eq_sum_card_fiberwise hmaps_j]
          _ = Z.card := by simp
      have hpow_factor :
          ∏ j : Fin (bMax t - bCut t), (2 * (Hbound t : ℝ)) ^ (Jf j).card =
          (2 * (Hbound t : ℝ)) ^ R := by
        rw [Finset.prod_pow_eq_pow_sum, hsum_Jf]
      have hreidx_I :
          ∏ j : Fin (bMax t - bCut t),
            (((Jf j).card.factorial : ℝ) * blockWeight (bCut t + j.1) (Jf j).card) =
          ∏ b ∈ I,
            (((Finset.univ.filter fun z : Z => (f z : ℕ) = b).card).factorial : ℝ) *
            blockWeight b ((Finset.univ.filter fun z : Z => (f z : ℕ) = b).card) := by
        refine Finset.prod_bij (fun j _ => bCut t + j.1) ?_ ?_ ?_ ?_
        · intro j _
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro j₁ _ j₂ _ heq
          exact Fin.ext (by omega)
        · intro b hb
          rw [Finset.mem_Ico] at hb
          exact ⟨⟨b - bCut t, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
        · intro j _
          rw [hJf_card j]
      rwa [hpow_factor, hreidx_I] at hprod_le
    have hcard_union : (BadY y).card ≤ ∑ f : Z → I, (HitF f).card :=
      le_trans (Finset.card_le_card hsub_f) Finset.card_biUnion_le
    have hsum_real : ((BadY y).card : ℝ) / (Fintype.card Ext : ℝ) ≤
        (2 * (Hbound t : ℝ)) ^ R * fiberWeight I Z := by
      calc
        ((BadY y).card : ℝ) / (Fintype.card Ext : ℝ)
            ≤ (∑ f : Z → I, ((HitF f).card : ℝ)) / (Fintype.card Ext : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hExt_pos.le
              exact_mod_cast hcard_union
        _ = ∑ f : Z → I, ((HitF f).card : ℝ) / (Fintype.card Ext : ℝ) := Finset.sum_div _ _ _
        _ ≤ ∑ f : Z → I,
              (2 * (Hbound t : ℝ)) ^ R *
                ∏ b ∈ I,
                  (((Finset.univ.filter fun z : Z => (f z : ℕ) = b).card).factorial : ℝ) *
                  blockWeight b ((Finset.univ.filter fun z : Z => (f z : ℕ) = b).card) :=
              Finset.sum_le_sum fun f _ => hHitF_bound f
        _ = (2 * (Hbound t : ℝ)) ^ R * fiberWeight I Z := by
              rw [← Finset.mul_sum]; rfl
    have hfw := fiberWeight_le I Z (ζ := (16 : ℝ) ^ K) (by positivity)
    rw [hZcard] at hfw
    have hgen := prod_genfun_le I hR_pos
    calc
      ((BadY y).card : ℝ) / (Fintype.card Ext : ℝ)
          ≤ (2 * (Hbound t : ℝ)) ^ R * fiberWeight I Z := hsum_real
      _ ≤ (2 * (Hbound t : ℝ)) ^ R *
            ((R.factorial : ℝ) * ((16 : ℝ) ^ K) ^ (-(R : ℤ)) *
              ∏ b ∈ I, (1 + (16 : ℝ) ^ K * ((16 : ℝ) ^ (b + 4))⁻¹) ^ (b + 4)) :=
            mul_le_mul_of_nonneg_left hfw (by positivity)
      _ = (2 * (Hbound t : ℝ)) ^ R * (R.factorial : ℝ) *
            (((16 : ℝ) ^ K) ^ (-(R : ℤ)) *
              ∏ b ∈ I, (1 + (16 : ℝ) ^ K * ((16 : ℝ) ^ (b + 4))⁻¹) ^ (b + 4)) := by ring
      _ ≤ (2 * (Hbound t : ℝ)) ^ R * (R.factorial : ℝ) *
            ((2 : ℝ) ^ R * (16 : ℝ) ^ K / (∏ i ∈ Finset.range R, (B i : ℝ))) :=
            mul_le_mul_of_nonneg_left hgen (by positivity)
      _ = (R.factorial : ℝ) * ((4 * (Hbound t : ℝ)) ^ R) * (16 : ℝ) ^ K /
            (∏ i ∈ Finset.range R, (B i : ℝ)) := by
            rw [show (4 * (Hbound t : ℝ)) ^ R = (2 : ℝ) ^ R * (2 * (Hbound t : ℝ)) ^ R by
              rw [← mul_pow]; ring]
            ring
  have hcard_u :
      (Finset.univ.filter fun ext : Ext =>
        BadEvent m t (appendPrefix hcut_le pref ext)).card ≤
      ∑ y ∈ Finset.Ico 1 (X t), (BadY y).card :=
    le_trans (Finset.card_le_card hsub_y) Finset.card_biUnion_le
  calc
    ((Finset.univ.filter fun ext : Ext =>
        BadEvent m t (appendPrefix hcut_le pref ext)).card : ℝ) / (Fintype.card Ext : ℝ)
        ≤ (∑ y ∈ Finset.Ico 1 (X t), ((BadY y).card : ℝ)) / (Fintype.card Ext : ℝ) := by
          refine div_le_div_of_nonneg_right ?_ hExt_pos.le
          exact_mod_cast hcard_u
    _ = ∑ y ∈ Finset.Ico 1 (X t), ((BadY y).card : ℝ) / (Fintype.card Ext : ℝ) :=
          Finset.sum_div _ _ _
    _ ≤ ∑ _y ∈ Finset.Ico 1 (X t),
          (R.factorial : ℝ) * ((4 * (Hbound t : ℝ)) ^ R) * (16 : ℝ) ^ K /
            (∏ i ∈ Finset.range R, (B i : ℝ)) :=
          Finset.sum_le_sum hBadY_bound
    _ = ((Finset.Ico 1 (X t)).card : ℝ) *
          ((R.factorial : ℝ) * ((4 * (Hbound t : ℝ)) ^ R) * (16 : ℝ) ^ K /
            (∏ i ∈ Finset.range R, (B i : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (X t : ℝ) *
          ((R.factorial : ℝ) * ((4 * (Hbound t : ℝ)) ^ R) * (16 : ℝ) ^ K /
            (∏ i ∈ Finset.range R, (B i : ℝ))) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : (Finset.Ico 1 (X t)).card ≤ X t := by simp
          exact_mod_cast this
    _ = (X t : ℝ) * (R.factorial : ℝ) * ((4 * (Hbound t : ℝ)) ^ R) * (16 : ℝ) ^ K /
          (∏ i ∈ Finset.range R, (B i : ℝ)) := by ring

/-- Pure `ℕ` asymptotic dominance: the denominator `∏_{i = t + 1}^{R - 1} B i` beats the numerator
by a factor of at least `2 ^ t` whenever `(16 * blockLevel t) ^ (96 * (m + 1)) ≤ 16 ^ blockLevel t`. -/
private lemma nat_dom_bound (m t : ℕ) (ht_10m : 10 * (m + 1) ≤ t) (ht_4 : 4 ≤ t)
    (hdom : (16 * blockLevel t) ^ (96 * (m + 1)) ≤ 16 ^ blockLevel t) :
    2 ^ t * 16 ^ (t + 1 + blockLevel (Rtarget m t - 1)) * (Rtarget m t).factorial *
      (4 * Hbound t) ^ Rtarget m t ≤
    ∏ i ∈ Finset.Ico (t + 1) (Rtarget m t), B i := by
  set R := Rtarget m t
  set K := blockLevel (R - 1)
  have hR_le_2t : R ≤ 2 * t := by
    have hdiv : t / (4 * (m + 1)) ≤ t / 4 :=
      Nat.div_le_div_left (by omega) (by norm_num)
    simp only [R, Rtarget]
    omega
  have hRfac : R.factorial ≤ (2 * t) ^ (2 * t) :=
    le_trans (Nat.factorial_le_pow R)
      (le_trans (Nat.pow_le_pow_left hR_le_2t R) (Nat.pow_le_pow_right (by omega) hR_le_2t))
  have hH_le : 4 * Hbound t ≤ 16 * t ^ 2 := by
    have := Hbound_le t ht_4
    omega
  have h4H_pow : (4 * Hbound t) ^ R ≤ 16 ^ (2 * t) * t ^ (4 * t) := by
    calc
      (4 * Hbound t) ^ R ≤ (16 * t ^ 2) ^ R := Nat.pow_le_pow_left hH_le R
      _ ≤ (16 * t ^ 2) ^ (2 * t) := Nat.pow_le_pow_right (by nlinarith) hR_le_2t
      _ = 16 ^ (2 * t) * (t ^ 2) ^ (2 * t) := mul_pow _ _ _
      _ = 16 ^ (2 * t) * t ^ (4 * t) := by rw [← pow_mul]; congr 2; ring
  have hK_le : t + 1 + K ≤ 4 * t := by
    have h1 : blockOf (R - 1) ≤ R - 1 := blockOf_le_self (R - 1)
    simp only [K, blockLevel]
    omega
  have h2t_le : 2 ^ t ≤ 16 ^ t := Nat.pow_le_pow_left (by norm_num) t
  have h2_2t : 2 ^ (2 * t) ≤ 16 ^ t := by
    calc
      2 ^ (2 * t) = (2 ^ 2) ^ t := by rw [pow_mul]
      _ ≤ 16 ^ t := Nat.pow_le_pow_left (by norm_num) t
  have hnum_le :
      2 ^ t * 16 ^ (t + 1 + K) * R.factorial * (4 * Hbound t) ^ R ≤
      (16 ^ 2 * t) ^ (6 * t) := by
    calc
      2 ^ t * 16 ^ (t + 1 + K) * R.factorial * (4 * Hbound t) ^ R
          ≤ 16 ^ t * 16 ^ (4 * t) * (2 * t) ^ (2 * t) * (16 ^ (2 * t) * t ^ (4 * t)) :=
            Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h2t_le
              (Nat.pow_le_pow_right (by norm_num) hK_le)) hRfac) h4H_pow
      _ = 16 ^ (7 * t) * 2 ^ (2 * t) * t ^ (6 * t) := by
            rw [mul_pow]
            have h16_7 : 16 ^ t * 16 ^ (4 * t) * 16 ^ (2 * t) = 16 ^ (7 * t) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            have ht_6 : t ^ (2 * t) * t ^ (4 * t) = t ^ (6 * t) := by
              rw [← pow_add]; congr 1; omega
            calc
              16 ^ t * 16 ^ (4 * t) * (2 ^ (2 * t) * t ^ (2 * t)) *
                  (16 ^ (2 * t) * t ^ (4 * t))
                  = (16 ^ t * 16 ^ (4 * t) * 16 ^ (2 * t)) * 2 ^ (2 * t) *
                    (t ^ (2 * t) * t ^ (4 * t)) := by ring
              _ = 16 ^ (7 * t) * 2 ^ (2 * t) * t ^ (6 * t) := by rw [h16_7, ht_6]
      _ ≤ 16 ^ (7 * t) * 16 ^ t * t ^ (6 * t) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2_2t)
      _ = 16 ^ (8 * t) * t ^ (6 * t) := by
            rw [← pow_add]; congr 2; omega
      _ ≤ (16 ^ 2) ^ (6 * t) * t ^ (6 * t) := by
            refine Nat.mul_le_mul_right _ ?_
            rw [← pow_mul]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
      _ = (16 ^ 2 * t) ^ (6 * t) := (mul_pow _ _ _).symm
  have hdiv_ge : 1 ≤ t / (4 * (m + 1)) := Nat.div_pos (by omega) (by positivity)
  have h6t_le : 6 * t ≤ 48 * (m + 1) * (t / (4 * (m + 1))) := by
    have hlt := Nat.lt_mul_div_succ t (by positivity : 0 < 4 * (m + 1))
    have hle : t ≤ 8 * (m + 1) * (t / (4 * (m + 1))) := by
      have : 4 * (m + 1) * (t / (4 * (m + 1)) + 1) =
          4 * (m + 1) * (t / (4 * (m + 1))) + 4 * (m + 1) := by ring
      nlinarith
    nlinarith
  have ht_sq : t ≤ (blockLevel t) ^ 2 := le_of_lt (lt_blockLevel_sq t)
  have hden_ge : (16 ^ blockLevel t) ^ (t / (4 * (m + 1))) ≤
      ∏ i ∈ Finset.Ico (t + 1) R, B i := by
    have hcard_Ico : (Finset.Ico (t + 1) R).card = t / (4 * (m + 1)) := by
      simp [R, Rtarget]
    calc
      (16 ^ blockLevel t) ^ (t / (4 * (m + 1)))
          = ∏ _i ∈ Finset.Ico (t + 1) R, 16 ^ blockLevel t := by
            rw [Finset.prod_const, hcard_Ico]
      _ ≤ ∏ i ∈ Finset.Ico (t + 1) R, B i := by
            refine Finset.prod_le_prod fun i hi => ?_
            rw [Finset.mem_Ico] at hi
            exact B_mono (by omega : t ≤ i)
  calc
    2 ^ t * 16 ^ (t + 1 + K) * R.factorial * (4 * Hbound t) ^ R
        ≤ (16 ^ 2 * t) ^ (6 * t) := hnum_le
    _ ≤ (16 ^ 2 * (blockLevel t) ^ 2) ^ (6 * t) :=
          Nat.pow_le_pow_left (Nat.mul_le_mul_left _ ht_sq) _
    _ = (16 * blockLevel t) ^ (12 * t) := by
          rw [← mul_pow, ← pow_mul]
          congr 1; ring
    _ ≤ (16 * blockLevel t) ^ (96 * (m + 1) * (t / (4 * (m + 1)))) :=
          Nat.pow_le_pow_right (by have := four_le_blockLevel t; positivity)
            (by
              have hmul2 : 96 * (m + 1) * (t / (4 * (m + 1))) =
                  2 * (48 * (m + 1) * (t / (4 * (m + 1)))) := by ring
              omega)
    _ = ((16 * blockLevel t) ^ (96 * (m + 1))) ^ (t / (4 * (m + 1))) := pow_mul _ _ _
    _ ≤ (16 ^ blockLevel t) ^ (t / (4 * (m + 1))) :=
          Nat.pow_le_pow_left hdom _
    _ ≤ ∏ i ∈ Finset.Ico (t + 1) R, B i := hden_ge

/-- Step 4: Uniform conditional probability tail bound. For each accuracy index `m`, there exists
`t₀ ≥ max (m + 3) (10 * (m + 1))` such that for all `t ≥ t₀`, `uncoveredSet` has size `≥ Rtarget`
and `condProb (bMax t) (BadEvent m t) (bCut t) pref ≤ 2^(-t)` uniformly over all prefixes `pref`. -/
theorem exists_condProb_BadEvent_le (m : ℕ) :
    ∃ t₀ : ℕ, m + 3 ≤ t₀ ∧ 10 * (m + 1) ≤ t₀ ∧
      (∀ t ≥ t₀, ∀ (pref : Prefix BlockChoice (bCut t)) (y : ℕ),
        Rtarget m t ≤ (uncoveredSet m t pref y).card) ∧
      (∀ t ≥ t₀, ∀ (pref : Prefix BlockChoice (bCut t)),
        condProb (bMax t) (BadEvent m t) (bCut t) pref ≤ (2 : ℝ) ^ (-(t : ℤ))) := by
  obtain ⟨t₁, _, ht₁⟩ := exists_uncovered_card_ge m
  obtain ⟨K_dom, hK_dom⟩ :=
    exists_mul_pow_le_sixteen_pow (16 ^ (96 * (m + 1))) (96 * (m + 1))
  have hdom_t : ∀ᶠ t : ℕ in atTop,
      (16 * blockLevel t) ^ (96 * (m + 1)) ≤ 16 ^ blockLevel t := by
    filter_upwards [tendsto_blockLevel.eventually (eventually_ge_atTop K_dom)] with t ht
    have h := hK_dom (blockLevel t) ht
    rwa [← mul_pow] at h
  rw [Filter.eventually_atTop] at hdom_t
  obtain ⟨t₂, ht₂⟩ := hdom_t
  set t₀ := max (max t₁ t₂) (max (m + 3) (max (10 * (m + 1)) 4))
  refine ⟨t₀, ?_, ?_, ?_, ?_⟩
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  · intro t ht pref y
    exact ht₁ t (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht) pref y
  · intro t ht pref
    have ht_t1 : t₁ ≤ t := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) ht
    have ht_t2 : t₂ ≤ t := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) ht
    have ht_10m : 10 * (m + 1) ≤ t :=
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)).trans ht
    have ht_4 : 4 ≤ t :=
      (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)).trans ht
    set R := Rtarget m t
    set K := blockLevel (R - 1)
    have ht1_le_R : t + 1 ≤ R := by simp [R, Rtarget]
    have hratio := condProb_BadEvent_le_ratio m t pref (ht₁ t ht_t1 pref)
    have hnat_dom := nat_dom_bound m t ht_10m ht_4 (ht₂ t ht_t2)
    have hX_eq : X t = 16 ^ (t + 1) * ∏ i ∈ Finset.range (t + 1), B i := by
      simp [X, Finset.prod_mul_distrib]
    have hB_split : ∏ i ∈ Finset.range R, B i =
        (∏ i ∈ Finset.range (t + 1), B i) * ∏ i ∈ Finset.Ico (t + 1) R, B i :=
      (Finset.prod_range_mul_prod_Ico B ht1_le_R).symm
    have hprod_pos1 : (0 : ℝ) < ∏ i ∈ Finset.range (t + 1), (B i : ℝ) :=
      Finset.prod_pos fun i _ => by exact_mod_cast B_pos i
    have hprod_pos2 : (0 : ℝ) < ∏ i ∈ Finset.Ico (t + 1) R, (B i : ℝ) :=
      Finset.prod_pos fun i _ => by exact_mod_cast B_pos i
    have hX_real : (X t : ℝ) = (16 : ℝ) ^ (t + 1) * ∏ i ∈ Finset.range (t + 1), (B i : ℝ) := by
      exact_mod_cast hX_eq
    have hB_real : (∏ i ∈ Finset.range R, (B i : ℝ)) =
        (∏ i ∈ Finset.range (t + 1), (B i : ℝ)) * ∏ i ∈ Finset.Ico (t + 1) R, (B i : ℝ) := by
      exact_mod_cast hB_split
    have hdom_real :
        (2 : ℝ) ^ t * (16 : ℝ) ^ (t + 1 + K) * (R.factorial : ℝ) * ((4 * (Hbound t : ℝ)) ^ R) ≤
        ∏ i ∈ Finset.Ico (t + 1) R, (B i : ℝ) := by
      exact_mod_cast hnat_dom
    refine le_trans hratio ?_
    rw [hX_real, hB_real, zpow_neg, zpow_natCast]
    have hsimp :
        ((16 : ℝ) ^ (t + 1) * ∏ i ∈ Finset.range (t + 1), (B i : ℝ)) *
          (R.factorial : ℝ) * (4 * (Hbound t : ℝ)) ^ R * (16 : ℝ) ^ K /
          ((∏ i ∈ Finset.range (t + 1), (B i : ℝ)) * ∏ i ∈ Finset.Ico (t + 1) R, (B i : ℝ)) =
        ((16 : ℝ) ^ (t + 1 + K) * (R.factorial : ℝ) * (4 * (Hbound t : ℝ)) ^ R) /
          ∏ i ∈ Finset.Ico (t + 1) R, (B i : ℝ) := by
      rw [pow_add (16 : ℝ) (t + 1) K]
      field_simp [hprod_pos1.ne', hprod_pos2.ne']
    rw [hsimp, div_le_iff₀ hprod_pos2, inv_eq_one_div, one_div_mul_eq_div,
      le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ t)]
    linarith

end Erdos1101
