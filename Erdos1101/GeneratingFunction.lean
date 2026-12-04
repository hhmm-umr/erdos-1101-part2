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

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.GCD.BigOperators

/-!
# Single-Block Hit Probability and Generating Function Tail Bound

This module proves the three combinatorial/analytic engines behind Step 4 of the proof of
Erdős Problem #1101 (Part 2):

1. `single_block_hit_prob_le`: For pairwise disjoint divisor pools `divPool b z` (`z ∈ J`),
   the fraction of `BlockChoice b` intersecting every `divPool b z` is bounded via falling
   factorials and the Chebyshev block lower bound.
2. `sum_cVal_mul_pow` and `fiberWeight_le`: Exact finite inductive identity for the fiber-weighted
   sum over all assignments `f : Z → I`, yielding an exponential moment / generating function
   upper bound for any `ζ > 0`.
3. `prod_genfun_le`: Saddle-point evaluation at `ζ = 16 ^ (blockLevel (R - 1))`.
-/

@[expose] public section

open Nat

namespace Erdos1101

/-! ### Divisor pools and single-block hit probability -/

/-- Primes in block `b` dividing `z`. -/
def divPool (b z : ℕ) : Finset ℕ :=
  (primePool b).filter fun p => p ∣ z

lemma divPool_subset_primePool (b z : ℕ) : divPool b z ⊆ primePool b :=
  Finset.filter_subset _ _

lemma prod_primes_dvd_of_subset {S : Finset ℕ} {z : ℕ}
    (hprime : ∀ p ∈ S, p.Prime) (hdvd : ∀ p ∈ S, p ∣ z) :
    (∏ p ∈ S, p) ∣ z := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.prod_insert hp]
    have hps : Nat.Coprime p (∏ q ∈ s, q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hp' := hprime p (Finset.mem_insert_self _ _)
      have hq' := hprime q (Finset.mem_insert_of_mem hq)
      exact (Nat.coprime_primes hp' hq').mpr fun heq => hp (heq ▸ hq)
    exact hps.mul_dvd_of_dvd_of_dvd (hdvd p (Finset.mem_insert_self _ _))
      (ih (fun q hq => hprime q (Finset.mem_insert_of_mem hq))
          (fun q hq => hdvd q (Finset.mem_insert_of_mem hq)))

private lemma choose_sub_mul_descFactorial :
    ∀ {r M N : ℕ}, r ≤ M → M ≤ N →
      (N - r).choose (M - r) * N.descFactorial r = N.choose M * M.descFactorial r := by
  intro r
  induction r with
  | zero => intro M N _ _; simp
  | succ r ih =>
    intro M N hrM hMN
    have hr' : r ≤ M := by omega
    have h1 : (N - (r + 1)).choose (M - (r + 1)) * (N - r) =
        (M - r) * (N - r).choose (M - r) := by
      have hNr : N - r = (N - (r + 1)) + 1 := by omega
      have hMr : M - r = (M - (r + 1)) + 1 := by omega
      -- Use `Nat.choose_succ_right_eq` on `n = N - r`, `k = M - (r + 1)`
      have hc := Nat.choose_succ_right_eq (N - r) (M - (r + 1))
      -- Also `Nat.choose_succ_left` via `choose (n+1) (k+1) * (k+1) = (n+1) * choose n k`
      have hpas : (N - r).choose (M - r) * (M - r) =
          (N - r) * (N - (r + 1)).choose (M - (r + 1)) := by
        rw [hNr, hMr]
        have hfact := Nat.choose_mul_factorial_mul_factorial (show M - (r + 1) ≤ N - (r + 1) by omega)
        have hfact2 := Nat.choose_mul_factorial_mul_factorial
          (show M - (r + 1) + 1 ≤ N - (r + 1) + 1 by omega)
        have hsub : N - (r + 1) + 1 - (M - (r + 1) + 1) = N - (r + 1) - (M - (r + 1)) := by omega
        rw [hsub, Nat.factorial_succ (M - (r + 1)), Nat.factorial_succ (N - (r + 1))] at hfact2
        have hpos : 0 < (M - (r + 1)).factorial * (N - (r + 1) - (M - (r + 1))).factorial :=
          Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
        have hmul :
            ((N - (r + 1) + 1).choose (M - (r + 1) + 1) * (M - (r + 1) + 1)) *
              ((M - (r + 1)).factorial * (N - (r + 1) - (M - (r + 1))).factorial) =
            ((N - (r + 1) + 1) * (N - (r + 1)).choose (M - (r + 1))) *
              ((M - (r + 1)).factorial * (N - (r + 1) - (M - (r + 1))).factorial) := by
          calc
            ((N - (r + 1) + 1).choose (M - (r + 1) + 1) * (M - (r + 1) + 1)) *
                ((M - (r + 1)).factorial * (N - (r + 1) - (M - (r + 1))).factorial)
                = (N - (r + 1) + 1).choose (M - (r + 1) + 1) *
                  ((M - (r + 1) + 1) * (M - (r + 1)).factorial) *
                  (N - (r + 1) - (M - (r + 1))).factorial := by ring
            _ = (N - (r + 1) + 1) * (N - (r + 1)).factorial := hfact2
            _ = (N - (r + 1) + 1) * ((N - (r + 1)).choose (M - (r + 1)) *
                  (M - (r + 1)).factorial * (N - (r + 1) - (M - (r + 1))).factorial) := by
                  rw [hfact]
            _ = ((N - (r + 1) + 1) * (N - (r + 1)).choose (M - (r + 1))) *
                  ((M - (r + 1)).factorial * (N - (r + 1) - (M - (r + 1))).factorial) := by ring
        exact Nat.eq_of_mul_eq_mul_right hpos hmul
      linarith
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    calc
      (N - (r + 1)).choose (M - (r + 1)) * ((N - r) * N.descFactorial r)
          = ((N - (r + 1)).choose (M - (r + 1)) * (N - r)) * N.descFactorial r := by ring
      _ = ((M - r) * (N - r).choose (M - r)) * N.descFactorial r := by rw [h1]
      _ = (M - r) * ((N - r).choose (M - r) * N.descFactorial r) := by ring
      _ = (M - r) * (N.choose M * M.descFactorial r) := by rw [ih hr' hMN]
      _ = N.choose M * ((M - r) * M.descFactorial r) := by ring

private lemma pow_le_two_pow_mul_descFactorial :
    ∀ {r M N : ℕ}, r ≤ M → 2 * M ≤ N → N ^ r ≤ 2 ^ r * N.descFactorial r := by
  intro r
  induction r with
  | zero => intro M N _ _; simp
  | succ r ih =>
    intro M N hrM h2M
    rw [pow_succ, pow_succ, Nat.descFactorial_succ]
    have hstep : N ≤ 2 * (N - r) := by omega
    calc
      N ^ r * N ≤ (2 ^ r * N.descFactorial r) * (2 * (N - r)) :=
        Nat.mul_le_mul (ih (by omega) h2M) hstep
      _ = 2 ^ r * 2 * ((N - r) * N.descFactorial r) := by ring

/-- Single-block hit probability bound: for pairwise disjoint divisor pools `divPool b z`
(`z ∈ J`) with `(b + 4) * #(divPool b z) ≤ H`, the fraction of `BlockChoice b` intersecting
every `divPool b z` is at most `(#J)! * choose (b + 4) (#J) * (2 * H / 16^(b + 4))^(#J)`. -/
theorem single_block_hit_prob_le (b H : ℕ) (J : Finset ℕ)
    (hdisj : ∀ z₁ ∈ J, ∀ z₂ ∈ J, z₁ ≠ z₂ → Disjoint (divPool b z₁) (divPool b z₂))
    (hH : ∀ z ∈ J, (b + 4) * (divPool b z).card ≤ H) :
    ((Finset.univ.filter fun c : BlockChoice b =>
        ∀ z ∈ J, (c.1 ∩ divPool b z).Nonempty).card : ℝ) /
      (Fintype.card (BlockChoice b) : ℝ) ≤
    (J.card.factorial : ℝ) * ((b + 4).choose J.card : ℝ) *
      ((2 * (H : ℝ)) / (16 : ℝ) ^ (b + 4)) ^ J.card := by
  classical
  set M := b + 4
  set N := (primePool b).card
  set r := J.card
  by_cases hrM : M < r
  · have hempty : (Finset.univ.filter fun c : BlockChoice b =>
        ∀ z ∈ J, (c.1 ∩ divPool b z).Nonempty) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro c _ hhit
      have hcard_le : J.card ≤ c.1.card := by
        refine Finset.card_le_card_of_injOn
          (fun z => if hz : z ∈ J then (hhit z hz).choose else 0) ?_ ?_
        · intro z hz
          have hzJ : z ∈ J := Finset.mem_coe.mp hz
          dsimp only
          rw [Finset.mem_coe, dite_eq_left_of_eq_true (eq_true hzJ)]
          exact (Finset.mem_inter.mp (hhit z hzJ).choose_spec).1
        · intro z₁ hz₁ z₂ hz₂ heq
          have hz₁' : z₁ ∈ J := Finset.mem_coe.mp hz₁
          have hz₂' : z₂ ∈ J := Finset.mem_coe.mp hz₂
          dsimp only at heq
          rw [dite_eq_left_of_eq_true (eq_true hz₁'),
            dite_eq_left_of_eq_true (eq_true hz₂')] at heq
          by_contra hne
          have h1 := (Finset.mem_inter.mp (hhit z₁ hz₁').choose_spec).2
          have h2 := (Finset.mem_inter.mp (hhit z₂ hz₂').choose_spec).2
          rw [heq] at h1
          exact Finset.disjoint_left.mp (hdisj z₁ hz₁' z₂ hz₂' hne) h1 h2
      have := c.card_eq
      omega
    rw [hempty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  · have hrM' : r ≤ M := Nat.le_of_not_lt hrM
    have h2M : 2 * M ≤ N := two_mul_le_primePool_card b
    have hMN : M ≤ N := by omega
    let GoodSets : Finset (Finset ℕ) :=
      ((primePool b).powersetCard M).filter fun S => ∀ z ∈ J, (S ∩ divPool b z).Nonempty
    have hcard_eq :
        (Finset.univ.filter fun c : BlockChoice b =>
          ∀ z ∈ J, (c.1 ∩ divPool b z).Nonempty).card = GoodSets.card := by
      refine Finset.card_bij (fun c _ => c.1) ?_ ?_ ?_
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, GoodSets] at hc ⊢
        exact ⟨c.2, hc⟩
      · intro c₁ _ c₂ _ h
        exact Subtype.ext h
      · intro S hS
        simp only [GoodSets, Finset.mem_filter] at hS
        refine ⟨⟨S, hS.1⟩, ?_, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.2⟩
    let imgOf : (∀ z ∈ J, ℕ) → Finset ℕ := fun f =>
      J.attach.image fun z => f z.1 z.2
    let fib : (∀ z ∈ J, ℕ) → Finset (Finset ℕ) := fun f =>
      ((primePool b \ imgOf f).powersetCard (M - r)).image fun T => imgOf f ∪ T
    have hGood_sub : GoodSets ⊆ (J.pi fun z => divPool b z).biUnion fib := by
      intro S hS
      simp only [GoodSets, Finset.mem_filter, Finset.mem_powersetCard] at hS
      obtain ⟨⟨hSsub, hScard⟩, hhit⟩ := hS
      let f : ∀ z ∈ J, ℕ := fun z hz => (hhit z hz).choose
      have hf_mem : f ∈ J.pi fun z => divPool b z := by
        rw [Finset.mem_pi]
        intro z hz
        exact (Finset.mem_inter.mp (hhit z hz).choose_spec).2
      have himg_sub_S : imgOf f ⊆ S := by
        intro p hp
        simp only [imgOf, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hp
        rcases hp with ⟨z, hz, rfl⟩
        exact (Finset.mem_inter.mp (hhit z hz).choose_spec).1
      have himg_card : (imgOf f).card = r := by
        dsimp only [imgOf]
        rw [Finset.card_image_of_injOn]
        · simp [r]
        · intro z₁ _ z₂ _ heq
          dsimp only [f] at heq
          by_contra hne
          have h1 := (Finset.mem_inter.mp (hhit z₁.1 z₁.2).choose_spec).2
          have h2 := (Finset.mem_inter.mp (hhit z₂.1 z₂.2).choose_spec).2
          rw [heq] at h1
          exact Finset.disjoint_left.mp
            (hdisj z₁.1 z₁.2 z₂.1 z₂.2 (fun h => hne (Subtype.ext h))) h1 h2
      rw [Finset.mem_biUnion]
      refine ⟨f, hf_mem, ?_⟩
      simp only [fib, Finset.mem_image, Finset.mem_powersetCard]
      refine ⟨S \ imgOf f, ⟨?_, ?_⟩, Finset.union_sdiff_of_subset himg_sub_S⟩
      · intro p hp
        simp only [Finset.mem_sdiff] at hp ⊢
        exact ⟨hSsub hp.1, hp.2⟩
      · rw [Finset.card_sdiff_of_subset himg_sub_S, hScard, himg_card]
    have hfib_card : ∀ f ∈ J.pi fun z => divPool b z,
        (fib f).card ≤ (N - r).choose (M - r) := by
      intro f hf
      rw [Finset.mem_pi] at hf
      have himg_sub : imgOf f ⊆ primePool b := by
        intro p hp
        simp only [imgOf, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hp
        rcases hp with ⟨z, hz, rfl⟩
        exact divPool_subset_primePool b z (hf z hz)
      have himg_card : (imgOf f).card = r := by
        dsimp only [imgOf]
        rw [Finset.card_image_of_injOn]
        · simp [r]
        · intro z₁ _ z₂ _ heq
          dsimp only at heq
          by_contra hne
          have h1 := hf z₁.1 z₁.2
          have h2 := hf z₂.1 z₂.2
          rw [heq] at h1
          exact Finset.disjoint_left.mp
            (hdisj z₁.1 z₁.2 z₂.1 z₂.2 (fun h => hne (Subtype.ext h))) h1 h2
      calc
        (fib f).card ≤ ((primePool b \ imgOf f).powersetCard (M - r)).card :=
          Finset.card_image_le
        _ = (primePool b \ imgOf f).card.choose (M - r) := Finset.card_powersetCard _ _
        _ = (N - r).choose (M - r) := by
          rw [Finset.card_sdiff_of_subset himg_sub, himg_card]
    have hGood_card : GoodSets.card ≤ (∏ z ∈ J, (divPool b z).card) * (N - r).choose (M - r) := by
      calc
        GoodSets.card ≤ ((J.pi fun z => divPool b z).biUnion fib).card :=
          Finset.card_le_card hGood_sub
        _ ≤ ∑ f ∈ J.pi fun z => divPool b z, (fib f).card := Finset.card_biUnion_le
        _ ≤ ∑ _f ∈ J.pi fun z => divPool b z, (N - r).choose (M - r) :=
          Finset.sum_le_sum hfib_card
        _ = (J.pi fun z => divPool b z).card * (N - r).choose (M - r) := by simp
        _ = (∏ z ∈ J, (divPool b z).card) * (N - r).choose (M - r) := by rw [Finset.card_pi]
    have hchoose_pos : 0 < N.choose M := Nat.choose_pos hMN
    have hN_pos : 0 < N := by omega
    have hdesc_pos : 0 < N.descFactorial r :=
      Nat.descFactorial_pos.mpr (by omega)
    have hratio :
        ((N - r).choose (M - r) : ℝ) / (N.choose M : ℝ) ≤
        (r.factorial : ℝ) * (M.choose r : ℝ) * (2 / (N : ℝ)) ^ r := by
      have hid : ((N - r).choose (M - r) : ℝ) * (N.descFactorial r : ℝ) =
          (N.choose M : ℝ) * (M.descFactorial r : ℝ) := by
        exact_mod_cast choose_sub_mul_descFactorial hrM' hMN
      have hMdesc : (M.descFactorial r : ℝ) = (r.factorial : ℝ) * (M.choose r : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose M r
      have hNdesc : ((N : ℝ) ^ r) ≤ (2 : ℝ) ^ r * (N.descFactorial r : ℝ) := by
        exact_mod_cast pow_le_two_pow_mul_descFactorial hrM' h2M
      have h1 : ((N - r).choose (M - r) : ℝ) / (N.choose M : ℝ) =
          (M.descFactorial r : ℝ) / (N.descFactorial r : ℝ) := by
        rw [div_eq_div_iff (by exact_mod_cast hchoose_pos.ne') (by exact_mod_cast hdesc_pos.ne')]
        linarith
      rw [h1, hMdesc, div_pow, ← mul_div_assoc]
      rw [div_le_div_iff₀ (by exact_mod_cast hdesc_pos) (by positivity)]
      have hnonneg : (0 : ℝ) ≤ (r.factorial : ℝ) * (M.choose r : ℝ) := by positivity
      calc
        (r.factorial : ℝ) * (M.choose r : ℝ) * (N : ℝ) ^ r
            ≤ (r.factorial : ℝ) * (M.choose r : ℝ) * ((2 : ℝ) ^ r * (N.descFactorial r : ℝ)) :=
              mul_le_mul_of_nonneg_left hNdesc hnonneg
        _ = (r.factorial : ℝ) * (M.choose r : ℝ) * (2 : ℝ) ^ r * (N.descFactorial r : ℝ) := by ring
    have hcheb : (16 : ℝ) ^ M ≤ (M : ℝ) * (N : ℝ) := by
      exact_mod_cast chebyshev_block_prime_bound b
    have hprod_bound :
        (∏ z ∈ J, ((divPool b z).card : ℝ)) * (2 / (N : ℝ)) ^ r ≤
        ((2 * (H : ℝ)) / (16 : ℝ) ^ M) ^ r := by
      have h2N : (2 / (N : ℝ)) ^ r = ∏ _z ∈ J, (2 / (N : ℝ)) := by
        rw [Finset.prod_const]
      have hrhs : ((2 * (H : ℝ)) / (16 : ℝ) ^ M) ^ r =
          ∏ _z ∈ J, ((2 * (H : ℝ)) / (16 : ℝ) ^ M) := by
        rw [Finset.prod_const]
      rw [h2N, hrhs, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod₀ (fun z _ => by positivity) fun z hz => ?_
      have hzH : (M : ℝ) * ((divPool b z).card : ℝ) ≤ (H : ℝ) := by
        exact_mod_cast hH z hz
      rw [mul_div_assoc', div_le_div_iff₀ (by exact_mod_cast hN_pos) (by positivity)]
      have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
      have hmul :
          (M : ℝ) * (((divPool b z).card : ℝ) * 2 * (16 : ℝ) ^ M) ≤
          (M : ℝ) * (2 * (H : ℝ) * (N : ℝ)) := by
        calc
          (M : ℝ) * (((divPool b z).card : ℝ) * 2 * (16 : ℝ) ^ M)
              = 2 * ((M : ℝ) * ((divPool b z).card : ℝ)) * (16 : ℝ) ^ M := by ring
          _ ≤ 2 * (H : ℝ) * ((M : ℝ) * (N : ℝ)) := by
              refine mul_le_mul ?_ hcheb (by positivity) (by positivity)
              linarith
          _ = (M : ℝ) * (2 * (H : ℝ) * (N : ℝ)) := by ring
      exact le_of_mul_le_mul_left hmul hMpos
    rw [hcard_eq, card_blockChoice]
    have hGood_real :
        (GoodSets.card : ℝ) ≤
        (∏ z ∈ J, ((divPool b z).card : ℝ)) * ((N - r).choose (M - r) : ℝ) := by
      exact_mod_cast hGood_card
    calc
      (GoodSets.card : ℝ) / (N.choose M : ℝ)
          ≤ ((∏ z ∈ J, ((divPool b z).card : ℝ)) * ((N - r).choose (M - r) : ℝ)) /
            (N.choose M : ℝ) :=
            div_le_div_of_nonneg_right hGood_real (by positivity)
      _ = (∏ z ∈ J, ((divPool b z).card : ℝ)) *
          (((N - r).choose (M - r) : ℝ) / (N.choose M : ℝ)) := by ring
      _ ≤ (∏ z ∈ J, ((divPool b z).card : ℝ)) *
          ((r.factorial : ℝ) * (M.choose r : ℝ) * (2 / (N : ℝ)) ^ r) :=
          mul_le_mul_of_nonneg_left hratio (Finset.prod_nonneg fun _ _ => by positivity)
      _ = (r.factorial : ℝ) * (M.choose r : ℝ) *
          ((∏ z ∈ J, ((divPool b z).card : ℝ)) * (2 / (N : ℝ)) ^ r) := by ring
      _ ≤ (r.factorial : ℝ) * (M.choose r : ℝ) *
          ((2 * (H : ℝ)) / (16 : ℝ) ^ M) ^ r :=
          mul_le_mul_of_nonneg_left hprod_bound (by positivity)

/-! ### Finite inductive generating function bound -/

/-- Weight `w b r = choose (b + 4) r * 16^(-(b + 4) * r)` for block `b` receiving `r` items. -/
noncomputable def blockWeight (b r : ℕ) : ℝ :=
  ((b + 4).choose r : ℝ) * ((16 : ℝ) ^ (b + 4))⁻¹ ^ r

lemma blockWeight_nonneg (b r : ℕ) : 0 ≤ blockWeight b r := by
  unfold blockWeight; positivity

lemma blockWeight_zero (b : ℕ) : blockWeight b 0 = 1 := by
  simp [blockWeight]

lemma blockWeight_eq_zero_of_gt {b r : ℕ} (h : b + 4 < r) : blockWeight b r = 0 := by
  simp [blockWeight, Nat.choose_eq_zero_of_lt h]

/-- Total fiber-weighted sum over all assignments `f : Z → I`. -/
noncomputable def fiberWeight (I Z : Finset ℕ) : ℝ :=
  ∑ f : Z → I, ∏ b ∈ I,
    (((Finset.univ.filter fun z : Z => (f z : ℕ) = b).card).factorial : ℝ) *
    blockWeight b ((Finset.univ.filter fun z : Z => (f z : ℕ) = b).card)

lemma fiberWeight_nonneg (I Z : Finset ℕ) : 0 ≤ fiberWeight I Z := by
  refine Finset.sum_nonneg fun f _ => Finset.prod_nonneg fun b _ => ?_
  exact mul_nonneg (by positivity) (blockWeight_nonneg _ _)

private lemma fiberWeight_congr_card (I : Finset ℕ) {Z₁ Z₂ : Finset ℕ}
    (hcard : Z₁.card = Z₂.card) :
    fiberWeight I Z₁ = fiberWeight I Z₂ := by
  classical
  have heq_card : Fintype.card Z₁ = Fintype.card Z₂ := by simpa using hcard
  let e : Z₁ ≃ Z₂ := Fintype.equivOfCardEq heq_card
  let ef : (Z₁ → I) ≃ (Z₂ → I) := Equiv.arrowCongr e (Equiv.refl _)
  unfold fiberWeight
  refine Fintype.sum_equiv ef _ _ fun f => ?_
  refine Finset.prod_congr rfl fun b _ => ?_
  have hfib : (Finset.univ.filter fun z : Z₁ => (f z : ℕ) = b).card =
      (Finset.univ.filter fun z : Z₂ => (ef f z : ℕ) = b).card := by
    refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      simpa [ef] using hz
    · intro z₁ _ z₂ _ h
      exact e.injective h
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      simpa [ef] using hz
  rw [hfib]

/-- Normalized coefficient `cVal I n = fiberWeight I (range n) / n!`. -/
noncomputable def cVal (I : Finset ℕ) (n : ℕ) : ℝ :=
  fiberWeight I (Finset.range n) / (n.factorial : ℝ)

lemma cVal_nonneg (I : Finset ℕ) (n : ℕ) : 0 ≤ cVal I n :=
  div_nonneg (fiberWeight_nonneg I _) (by positivity)

lemma fiberWeight_eq_factorial_mul_cVal (I Z : Finset ℕ) :
    fiberWeight I Z = (Z.card.factorial : ℝ) * cVal I Z.card := by
  rw [cVal, fiberWeight_congr_card I (by simp : Z.card = (Finset.range Z.card).card)]
  have hpos : (0 : ℝ) < (Z.card.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  field_simp [hpos.ne']

lemma cVal_empty (n : ℕ) : cVal ∅ n = if n = 0 then 1 else 0 := by
  cases n with
  | zero =>
    have hcard : (Finset.univ : Finset (↑(Finset.range 0 : Finset ℕ) → ↑(∅ : Finset ℕ))).card = 1 := by
      rw [Finset.card_univ, Fintype.card_eq_one_iff]
      exact ⟨fun z => absurd z.2 (by simp), fun f => by funext z; exact absurd z.2 (by simp)⟩
    simp only [cVal, fiberWeight, Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
    exact_mod_cast hcard
  | succ n =>
    have hempty : (Finset.univ : Finset (↑(Finset.range (n + 1) : Finset ℕ) → ↑(∅ : Finset ℕ))) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro f _
      have h0 : (0 : ℕ) ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.succ_pos n)
      exact Finset.notMem_empty _ (f ⟨0, h0⟩).2
    simp [cVal, fiberWeight, hempty]

lemma cVal_insert {b₀ : ℕ} {I : Finset ℕ} (hb₀ : b₀ ∉ I) (n : ℕ) :
    cVal (insert b₀ I) n = ∑ r ∈ Finset.range (n + 1), blockWeight b₀ r * cVal I (n - r) := by
  classical
  set Z := Finset.range n
  let fib0 : (Z → ↑(insert b₀ I)) → Finset ℕ := fun f =>
    Z.filter fun z => ∃ hz : z ∈ Z, (f ⟨z, hz⟩ : ℕ) = b₀
  have hmaps : ∀ f ∈ (Finset.univ : Finset (Z → ↑(insert b₀ I))), fib0 f ∈ Z.powerset := by
    intro f _
    exact Finset.mem_powerset.mpr (Finset.filter_subset _ _)
  have hsplit :
      fiberWeight (insert b₀ I) Z =
      ∑ A ∈ Z.powerset,
        (A.card.factorial : ℝ) * blockWeight b₀ A.card * fiberWeight I (Z \ A) := by
    unfold fiberWeight
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hAZ : A ⊆ Z := Finset.mem_powerset.mp hA
    rw [Finset.mul_sum]
    refine Finset.sum_bij
      (fun (f : Z → ↑(insert b₀ I)) (hf : f ∈ Finset.univ.filter fun f => fib0 f = A) =>
        (fun z : ↑(Z \ A) =>
          have hzZ : z.1 ∈ Z := (Finset.mem_sdiff.mp z.2).1
          have hne : (f ⟨z.1, hzZ⟩ : ℕ) ≠ b₀ := by
            intro heq
            have hmemFib : z.1 ∈ fib0 f := Finset.mem_filter.mpr ⟨hzZ, hzZ, heq⟩
            have hmemA : z.1 ∈ A := (Finset.mem_filter.mp hf).2 ▸ hmemFib
            exact (Finset.mem_sdiff.mp z.2).2 hmemA
          ⟨(f ⟨z.1, hzZ⟩ : ℕ), by
            rcases Finset.mem_insert.mp (f ⟨z.1, hzZ⟩).2 with h | h
            · exact absurd h hne
            · exact h⟩ : ↑(Z \ A) → ↑I)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f₁ hf₁ f₂ hf₂ heq
      have hA₁ : fib0 f₁ = A := (Finset.mem_filter.mp hf₁).2
      have hA₂ : fib0 f₂ = A := (Finset.mem_filter.mp hf₂).2
      funext z
      by_cases hzA : z.1 ∈ A
      · have h1 : (f₁ z : ℕ) = b₀ := by
          have hz1 : z.1 ∈ fib0 f₁ := hA₁.symm ▸ hzA
          rcases (Finset.mem_filter.mp hz1).2 with ⟨_, hval⟩
          exact hval
        have h2 : (f₂ z : ℕ) = b₀ := by
          have hz2 : z.1 ∈ fib0 f₂ := hA₂.symm ▸ hzA
          rcases (Finset.mem_filter.mp hz2).2 with ⟨_, hval⟩
          exact hval
        exact Subtype.ext (h1.trans h2.symm)
      · have hzs : z.1 ∈ Z \ A := Finset.mem_sdiff.mpr ⟨z.2, hzA⟩
        have hval := congrFun heq ⟨z.1, hzs⟩
        have hnat : (f₁ z : ℕ) = (f₂ z : ℕ) := congrArg (fun x : ↑I => x.1) hval
        exact Subtype.ext hnat
    · intro g _
      let f : Z → ↑(insert b₀ I) := fun z =>
        if hzA : z.1 ∈ A then
          ⟨b₀, Finset.mem_insert_self _ _⟩
        else
          ⟨(g ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, hzA⟩⟩ : ℕ),
            Finset.mem_insert_of_mem (g ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, hzA⟩⟩).2⟩
      have hfib : fib0 f = A := by
        ext z
        simp only [fib0, Finset.mem_filter, f]
        constructor
        · rintro ⟨hzZ, _, hval⟩
          by_contra hzA
          simp only [hzA, ↓reduceDIte] at hval
          exact hb₀ (hval ▸ (g ⟨z, Finset.mem_sdiff.mpr ⟨hzZ, hzA⟩⟩).2)
        · intro hzA
          refine ⟨hAZ hzA, hAZ hzA, ?_⟩
          simp [hzA]
      refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfib⟩, ?_⟩
      funext z
      have hzA : z.1 ∉ A := (Finset.mem_sdiff.mp z.2).2
      apply Subtype.ext
      simp [f, hzA]
    · intro f hf
      have hAf : fib0 f = A := (Finset.mem_filter.mp hf).2
      rw [Finset.prod_insert hb₀]
      have hcard0 : (Finset.univ.filter fun z : Z => (f z : ℕ) = b₀).card = A.card := by
        rw [← hAf]
        refine Finset.card_bij (fun z _ => z.1) ?_ ?_ ?_
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact Finset.mem_filter.mpr ⟨z.2, z.2, hz⟩
        · intro z₁ _ z₂ _ h
          exact Subtype.ext h
        · intro z hz
          simp only [fib0, Finset.mem_filter] at hz
          rcases hz with ⟨hzZ, _, hval⟩
          exact ⟨⟨z, hzZ⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hval⟩, rfl⟩
      rw [hcard0]
      congr 1
      refine Finset.prod_congr rfl fun b hb => ?_
      have hne_b : b ≠ b₀ := fun heq => hb₀ (heq ▸ hb)
      have hcard_b :
          (Finset.univ.filter fun z : Z => (f z : ℕ) = b).card =
          (Finset.univ.filter fun z : ↑(Z \ A) => (f ⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩ : ℕ) = b).card := by
        refine Finset.card_bij
          (fun z hz =>
            ⟨z.1, Finset.mem_sdiff.mpr ⟨z.2, by
              intro hmem
              have hmemFib : z.1 ∈ fib0 f := hAf.symm ▸ hmem
              rcases (Finset.mem_filter.mp hmemFib).2 with ⟨_, h0⟩
              have hb_eq : (f z : ℕ) = b := (Finset.mem_filter.mp hz).2
              exact hne_b (hb_eq.symm.trans h0)⟩⟩) ?_ ?_ ?_
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          exact hz
        · intro z₁ _ z₂ _ h
          have hnat : z₁.1 = z₂.1 := congrArg (fun x : ↑(Z \ A) => x.1) h
          exact Subtype.ext hnat
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          exact ⟨⟨z.1, (Finset.mem_sdiff.mp z.2).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz⟩, Subtype.ext rfl⟩
      rw [hcard_b]
  have hmaps_card : ∀ A ∈ Z.powerset, A.card ∈ Finset.range (n + 1) := by
    intro A hA
    rw [Finset.mem_range]
    have hle : A.card ≤ Z.card := Finset.card_le_card (Finset.mem_powerset.mp hA)
    simp only [Z, Finset.card_range] at hle
    omega
  have hgroup :
      fiberWeight (insert b₀ I) Z =
      (n.factorial : ℝ) * ∑ r ∈ Finset.range (n + 1), blockWeight b₀ r * cVal I (n - r) := by
    rw [hsplit, ← Finset.sum_fiberwise_of_maps_to hmaps_card, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    have hr_le : r ≤ n := by omega
    have hconst : ∀ A ∈ Z.powerset.filter fun A => A.card = r,
        (A.card.factorial : ℝ) * blockWeight b₀ A.card * fiberWeight I (Z \ A) =
        (r.factorial : ℝ) * ((n - r).factorial : ℝ) * blockWeight b₀ r * cVal I (n - r) := by
      intro A hA
      simp only [Finset.mem_filter, Finset.mem_powerset] at hA
      have hsdiff : (Z \ A).card = n - r := by
        rw [Finset.card_sdiff_of_subset hA.1, hA.2]
        simp [Z]
      rw [hA.2, fiberWeight_eq_factorial_mul_cVal I (Z \ A), hsdiff]
      ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hfilt_eq : Z.powerset.filter (fun A => A.card = r) = Z.powersetCard r := by
      ext A
      simp [Finset.mem_powersetCard]
    rw [hfilt_eq, Finset.card_powersetCard]
    simp only [Z, Finset.card_range]
    have hchoose : (n.choose r : ℝ) * (r.factorial : ℝ) * ((n - r).factorial : ℝ) =
        (n.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hr_le
    calc
      (n.choose r : ℝ) *
          ((r.factorial : ℝ) * ((n - r).factorial : ℝ) * blockWeight b₀ r * cVal I (n - r))
          = ((n.choose r : ℝ) * (r.factorial : ℝ) * ((n - r).factorial : ℝ)) *
            (blockWeight b₀ r * cVal I (n - r)) := by ring
      _ = (n.factorial : ℝ) * (blockWeight b₀ r * cVal I (n - r)) := by rw [hchoose]
  change fiberWeight (insert b₀ I) (Finset.range n) / (n.factorial : ℝ) = _
  rw [hgroup]
  have hpos : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  field_simp [hpos.ne']

lemma cVal_eq_zero_of_gt (I : Finset ℕ) :
    ∀ n : ℕ, ∑ b ∈ I, (b + 4) < n → cVal I n = 0 := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    intro n hn
    simp only [Finset.sum_empty] at hn
    rw [cVal_empty, ite_eq_right_iff]
    intro h0; omega
  | insert b₀ I hb₀ ih =>
    intro n hn
    rw [Finset.sum_insert hb₀] at hn
    rw [cVal_insert hb₀]
    refine Finset.sum_eq_zero fun r _ => ?_
    by_cases hrb : b₀ + 4 < r
    · rw [blockWeight_eq_zero_of_gt hrb, zero_mul]
    · have hgt : ∑ b ∈ I, (b + 4) < n - r := by omega
      rw [ih (n - r) hgt, mul_zero]

/-- Exact finite generating function identity:
`∑_{n ≤ ∑_{b ∈ I} (b + 4)} cVal I n * ζ^n = ∏_{b ∈ I} (1 + ζ / 16^(b + 4))^(b + 4)`. -/
theorem sum_cVal_mul_pow (I : Finset ℕ) (ζ : ℝ) :
    ∑ n ∈ Finset.range (∑ b ∈ I, (b + 4) + 1), cVal I n * ζ ^ n =
    ∏ b ∈ I, (1 + ζ * ((16 : ℝ) ^ (b + 4))⁻¹) ^ (b + 4) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    simp [cVal_empty]
  | insert b₀ I hb₀ ih =>
    rw [Finset.sum_insert hb₀, Finset.prod_insert hb₀, ← ih]
    set M := ∑ b ∈ I, (b + 4)
    set d := b₀ + 4
    have hbinom :
        (1 + ζ * ((16 : ℝ) ^ d)⁻¹) ^ d =
        ∑ r ∈ Finset.range (d + 1), blockWeight b₀ r * ζ ^ r := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp only [blockWeight, d, one_pow, mul_one, mul_pow]
      ring
    rw [hbinom, Finset.sum_mul_sum, ← Finset.sum_product']
    have hmaps : ∀ p ∈ Finset.range (d + 1) ×ˢ Finset.range (M + 1),
        p.1 + p.2 ∈ Finset.range (d + M + 1) := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_range] at hn
    rw [cVal_insert hb₀ n, Finset.sum_mul]
    have hfilt :
        ∑ p ∈ (Finset.range (d + 1) ×ˢ Finset.range (M + 1)).filter (fun p => p.1 + p.2 = n),
          blockWeight b₀ p.1 * ζ ^ p.1 * (cVal I p.2 * ζ ^ p.2) =
        ∑ r ∈ (Finset.range (n + 1)).filter (fun r => r ≤ d ∧ n - r ≤ M),
          blockWeight b₀ r * cVal I (n - r) * ζ ^ n := by
      refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp ⊢
        omega
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [Finset.mem_filter] at hp₁ hp₂
        exact Prod.ext heq (by omega)
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        refine ⟨(r, n - r), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro p hp
        simp only [Finset.mem_filter] at hp
        have hm : p.2 = n - p.1 := by omega
        rw [← hp.2, Nat.add_sub_cancel_left, pow_add]
        ring
    rw [hfilt]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun r hr hnot => ?_).symm
    simp only [Finset.mem_filter, hr, true_and, not_and_or, not_le] at hnot
    rcases hnot with hgt_d | hgt_M
    · rw [blockWeight_eq_zero_of_gt hgt_d, zero_mul, zero_mul]
    · rw [cVal_eq_zero_of_gt I (n - r) hgt_M, mul_zero, zero_mul]

/-- Generating function upper bound on `fiberWeight I Z` for any positive real parameter `ζ`. -/
theorem fiberWeight_le (I Z : Finset ℕ) {ζ : ℝ} (hζ : 0 < ζ) :
    fiberWeight I Z ≤
    (Z.card.factorial : ℝ) * ζ ^ (-(Z.card : ℤ)) *
      ∏ b ∈ I, (1 + ζ * ((16 : ℝ) ^ (b + 4))⁻¹) ^ (b + 4) := by
  rw [fiberWeight_eq_factorial_mul_cVal]
  have hle : cVal I Z.card ≤
      ζ ^ (-(Z.card : ℤ)) * ∏ b ∈ I, (1 + ζ * ((16 : ℝ) ^ (b + 4))⁻¹) ^ (b + 4) := by
    rw [← sum_cVal_mul_pow I ζ]
    by_cases hmem : Z.card ∈ Finset.range (∑ b ∈ I, (b + 4) + 1)
    · have hsingle : cVal I Z.card * ζ ^ Z.card ≤
          ∑ n ∈ Finset.range (∑ b ∈ I, (b + 4) + 1), cVal I n * ζ ^ n :=
        Finset.single_le_sum (fun n _ => mul_nonneg (cVal_nonneg I n) (by positivity)) hmem
      have hz_inv : ζ ^ (-(Z.card : ℤ)) * ζ ^ Z.card = 1 := by
        rw [zpow_neg, zpow_natCast, inv_mul_cancel₀ (pow_ne_zero _ hζ.ne')]
      calc
        cVal I Z.card = ζ ^ (-(Z.card : ℤ)) * (cVal I Z.card * ζ ^ Z.card) := by
          calc
            cVal I Z.card = 1 * cVal I Z.card := (one_mul _).symm
            _ = (ζ ^ (-(Z.card : ℤ)) * ζ ^ Z.card) * cVal I Z.card := by rw [hz_inv]
            _ = ζ ^ (-(Z.card : ℤ)) * (cVal I Z.card * ζ ^ Z.card) := by ring
        _ ≤ ζ ^ (-(Z.card : ℤ)) * ∑ n ∈ Finset.range (∑ b ∈ I, (b + 4) + 1), cVal I n * ζ ^ n :=
          mul_le_mul_of_nonneg_left hsingle (by positivity)
    · rw [Finset.mem_range] at hmem
      rw [cVal_eq_zero_of_gt I Z.card (by omega)]
      refine mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ =>
        mul_nonneg (cVal_nonneg I n) (by positivity))
  calc
    (Z.card.factorial : ℝ) * cVal I Z.card
        ≤ (Z.card.factorial : ℝ) *
          (ζ ^ (-(Z.card : ℤ)) * ∏ b ∈ I, (1 + ζ * ((16 : ℝ) ^ (b + 4))⁻¹) ^ (b + 4)) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (Z.card.factorial : ℝ) * ζ ^ (-(Z.card : ℤ)) *
        ∏ b ∈ I, (1 + ζ * ((16 : ℝ) ^ (b + 4))⁻¹) ^ (b + 4) := by ring

/-! ### Saddle-point evaluation -/

private lemma sum_tail_genfun_le (K D : ℕ) (hK : 4 ≤ K) :
    ∑ d ∈ Finset.range D, ((K + d : ℕ) : ℝ) * ((1 / 16 : ℝ) ^ d) ≤ 2 * (K : ℝ) := by
  have h1 : ∑ d ∈ Finset.range D, (1 / 16 : ℝ) ^ d ≤ 16 / 15 := by
    rw [geom_sum_eq (by norm_num : (1 / 16 : ℝ) ≠ 1)]
    have hpow : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ D := by positivity
    rw [show ((1 / 16 : ℝ) ^ D - 1) / ((1 / 16 : ℝ) - 1) = (1 - (1 / 16 : ℝ) ^ D) * (16 / 15) by
      ring]
    linarith
  have h2 : ∑ d ∈ Finset.range D, (d : ℝ) * (1 / 16 : ℝ) ^ d ≤ 8 / 7 := by
    calc
      ∑ d ∈ Finset.range D, (d : ℝ) * (1 / 16 : ℝ) ^ d
          ≤ ∑ d ∈ Finset.range D, (1 / 8 : ℝ) ^ d := by
            refine Finset.sum_le_sum fun d _ => ?_
            have hnat : d ≤ 2 ^ d := Nat.le_of_lt Nat.lt_two_pow_self
            have hreal : (d : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hnat
            calc
              (d : ℝ) * (1 / 16 : ℝ) ^ d ≤ (2 : ℝ) ^ d * (1 / 16 : ℝ) ^ d :=
                mul_le_mul_of_nonneg_right hreal (by positivity)
              _ = (1 / 8 : ℝ) ^ d := by rw [← mul_pow]; norm_num
      _ = ((1 / 8 : ℝ) ^ D - 1) / ((1 / 8 : ℝ) - 1) :=
            geom_sum_eq (by norm_num : (1 / 8 : ℝ) ≠ 1) D
      _ ≤ 8 / 7 := by
            have hpow : (0 : ℝ) ≤ (1 / 8 : ℝ) ^ D := by positivity
            rw [show ((1 / 8 : ℝ) ^ D - 1) / ((1 / 8 : ℝ) - 1) = (1 - (1 / 8 : ℝ) ^ D) * (8 / 7) by
              ring]
            linarith
  have hsplit :
      ∑ d ∈ Finset.range D, ((K + d : ℕ) : ℝ) * ((1 / 16 : ℝ) ^ d) =
      (K : ℝ) * (∑ d ∈ Finset.range D, (1 / 16 : ℝ) ^ d) +
      ∑ d ∈ Finset.range D, (d : ℝ) * (1 / 16 : ℝ) ^ d := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    push_cast
    ring
  rw [hsplit]
  have hKr : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  nlinarith

/-- Saddle-point bound at `ζ = 16 ^ (blockLevel (R - 1))`. -/
theorem prod_genfun_le (I : Finset ℕ) {R : ℕ} (hR : 1 ≤ R) :
    ((16 : ℝ) ^ blockLevel (R - 1)) ^ (-(R : ℤ)) *
      ∏ b ∈ I, (1 + (16 : ℝ) ^ blockLevel (R - 1) * ((16 : ℝ) ^ (b + 4))⁻¹) ^ (b + 4) ≤
    (2 : ℝ) ^ R * (16 : ℝ) ^ blockLevel (R - 1) / (∏ i ∈ Finset.range R, (B i : ℝ)) := by
  set bR := blockOf (R - 1) with hbR_def
  set K := blockLevel (R - 1) with hK_def
  set ζ : ℝ := (16 : ℝ) ^ K with hζ_def
  have hK_eq : K = bR + 4 := rfl
  have hK4 : 4 ≤ K := four_le_blockLevel (R - 1)
  have hζ_pos : 0 < ζ := by positivity
  have hfac_ge1 : ∀ b : ℕ, 1 ≤ (1 + ζ * ((16 : ℝ) ^ (b + 4))⁻¹) ^ (b + 4) := fun b =>
    one_le_pow₀ (by
      have h0 : (0 : ℝ) ≤ ζ * ((16 : ℝ) ^ (b + 4))⁻¹ := by positivity
      linarith)
  rw [← Finset.prod_filter_mul_prod_filter_not I (fun b => b < bR)]
  -- Bound small blocks `b < bR`
  have hsmall :
      ∏ b ∈ I.filter (· < bR), (1 + ζ * ((16 : ℝ) ^ (b + 4))⁻¹) ^ (b + 4) ≤
      (2 : ℝ) ^ blockStart bR * ζ ^ blockStart bR /
        (∏ i ∈ Finset.range (blockStart bR), (B i : ℝ)) := by
    have hsub : I.filter (· < bR) ⊆ Finset.range bR := by
      intro b hb
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hb).2
    calc
      ∏ b ∈ I.filter (· < bR), (1 + ζ * ((16 : ℝ) ^ (b + 4))⁻¹) ^ (b + 4)
          ≤ ∏ b ∈ Finset.range bR, (1 + ζ * ((16 : ℝ) ^ (b + 4))⁻¹) ^ (b + 4) :=
            Finset.prod_mono_set_of_one_le₀ hfac_ge1 hsub
      _ ≤ ∏ b ∈ Finset.range bR, (2 * ζ * ((16 : ℝ) ^ (b + 4))⁻¹) ^ (b + 4) := by
            refine Finset.prod_le_prod₀ (fun b _ => by positivity) fun b hb => ?_
            rw [Finset.mem_range] at hb
            refine pow_le_pow_left₀ (by positivity) ?_ _
            have hle : (16 : ℝ) ^ (b + 4) ≤ ζ := by
              rw [hζ_def]
              exact_mod_cast Nat.pow_le_pow_right (by norm_num : 0 < 16) (by omega : b + 4 ≤ K)
            have h1 : 1 ≤ ζ * ((16 : ℝ) ^ (b + 4))⁻¹ := by
              rw [← div_eq_mul_inv, one_le_div (by positivity)]
              exact hle
            linarith
      _ = (2 : ℝ) ^ blockStart bR * ζ ^ blockStart bR /
            (∏ i ∈ Finset.range (blockStart bR), (B i : ℝ)) := by
            have hprodB :
                (∏ i ∈ Finset.range (blockStart bR), (B i : ℝ)) =
                ∏ b ∈ Finset.range bR, ((16 : ℝ) ^ (b + 4)) ^ (b + 4) := by
              have hnat := prod_B_blockStart bR
              have hreal : ((∏ i ∈ Finset.range (blockStart bR), B i : ℕ) : ℝ) =
                  ((∏ b ∈ Finset.range bR, (16 ^ (b + 4)) ^ (b + 4) : ℕ) : ℝ) := by
                exact_mod_cast hnat
              simpa [Nat.cast_prod, Nat.cast_pow] using hreal
            rw [hprodB, div_eq_mul_inv, ← Finset.prod_inv_distrib]
            simp only [mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow_eq_pow_sum,
              blockStart, inv_pow]
  -- Bound large blocks `b ≥ bR`
  have hlarge :
      ∏ b ∈ I.filter (fun b => ¬ b < bR), (1 + ζ * ((16 : ℝ) ^ (b + 4))⁻¹) ^ (b + 4) ≤
      (16 : ℝ) ^ K := by
    let D := I.sup id + 1
    have hmap_sub :
        (I.filter (fun b => ¬ b < bR)).image (fun b => b - bR) ⊆ Finset.range D := by
      intro d hd
      rw [Finset.mem_image] at hd
      rcases hd with ⟨b, hb, rfl⟩
      have hbI : b ∈ I := (Finset.mem_filter.mp hb).1
      have hsup : b ≤ I.sup id := Finset.le_sup (f := id) hbI
      exact Finset.mem_range.mpr (by omega)
    have hreidx :
        ∏ b ∈ I.filter (fun b => ¬ b < bR), (1 + ζ * ((16 : ℝ) ^ (b + 4))⁻¹) ^ (b + 4) =
        ∏ d ∈ (I.filter (fun b => ¬ b < bR)).image (fun b => b - bR),
          (1 + (1 / 16 : ℝ) ^ d) ^ (K + d) := by
      refine Finset.prod_bij (fun b _ => b - bR) ?_ ?_ ?_ ?_
      · intro b hb
        exact Finset.mem_image_of_mem _ hb
      · intro b₁ hb₁ b₂ hb₂ heq
        have h1 : bR ≤ b₁ := Nat.le_of_not_lt (Finset.mem_filter.mp hb₁).2
        have h2 : bR ≤ b₂ := Nat.le_of_not_lt (Finset.mem_filter.mp hb₂).2
        omega
      · intro d hd
        rw [Finset.mem_image] at hd
        rcases hd with ⟨b, hb, rfl⟩
        exact ⟨b, hb, rfl⟩
      · intro b hb
        have hge : bR ≤ b := Nat.le_of_not_lt (Finset.mem_filter.mp hb).2
        have heq_exp : b + 4 = K + (b - bR) := by omega
        rw [heq_exp]
        congr 1
        have hpow_split : (16 : ℝ) ^ (K + (b - bR)) = (16 : ℝ) ^ K * (16 : ℝ) ^ (b - bR) :=
          pow_add _ _ _
        rw [hpow_split, mul_inv, one_div_pow]
        have hcancel : ζ * ((16 : ℝ) ^ K)⁻¹ = 1 := mul_inv_cancel₀ hζ_pos.ne'
        rw [← mul_assoc, hcancel, one_mul, one_div]
    rw [hreidx]
    have h1ge : ∀ d : ℕ, 1 ≤ (1 + (1 / 16 : ℝ) ^ d) ^ (K + d) := fun d =>
      one_le_pow₀ (by
        have h0 : (0 : ℝ) ≤ (1 / 16 : ℝ) ^ d := by positivity
        linarith)
    have hexp_bound :
        ∏ d ∈ (I.filter (fun b => ¬ b < bR)).image (fun b => b - bR),
          (1 + (1 / 16 : ℝ) ^ d) ^ (K + d) ≤
        Real.exp (2 * (K : ℝ)) := by
      calc
        ∏ d ∈ (I.filter (fun b => ¬ b < bR)).image (fun b => b - bR),
            (1 + (1 / 16 : ℝ) ^ d) ^ (K + d)
            ≤ ∏ d ∈ Finset.range D, (1 + (1 / 16 : ℝ) ^ d) ^ (K + d) :=
              Finset.prod_mono_set_of_one_le₀ h1ge hmap_sub
        _ ≤ ∏ d ∈ Finset.range D, Real.exp (((K + d : ℕ) : ℝ) * (1 / 16 : ℝ) ^ d) := by
              refine Finset.prod_le_prod₀ (fun d _ => by positivity) fun d _ => ?_
              calc
                (1 + (1 / 16 : ℝ) ^ d) ^ (K + d)
                    ≤ (Real.exp ((1 / 16 : ℝ) ^ d)) ^ (K + d) :=
                      pow_le_pow_left₀ (by positivity)
                        (by linarith [Real.add_one_le_exp ((1 / 16 : ℝ) ^ d)]) _
                _ = Real.exp (((K + d : ℕ) : ℝ) * (1 / 16 : ℝ) ^ d) := by
                      rw [← Real.exp_nat_mul]
        _ = Real.exp (∑ d ∈ Finset.range D, ((K + d : ℕ) : ℝ) * (1 / 16 : ℝ) ^ d) :=
              (Real.exp_sum _ _).symm
        _ ≤ Real.exp (2 * (K : ℝ)) := Real.exp_le_exp.mpr (sum_tail_genfun_le K D hK4)
    have hexp2_le : Real.exp (2 * (K : ℝ)) ≤ (16 : ℝ) ^ K := by
      have hexp1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hexp2 : Real.exp 2 ≤ 16 := by
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      calc
        Real.exp (2 * (K : ℝ)) = Real.exp ((K : ℕ) * (2 : ℝ)) := by congr 1; ring
        _ = (Real.exp 2) ^ K := Real.exp_nat_mul 2 K
        _ ≤ (16 : ℝ) ^ K := pow_le_pow_left₀ (Real.exp_pos 2).le hexp2 K
    exact le_trans hexp_bound hexp2_le
  -- Combine small blocks, large blocks, and `ζ ^ (-R)`
  have hbs_lt_R : blockStart bR < R := by
    have hle : blockStart bR ≤ R - 1 := by
      rw [hbR_def]
      exact blockStart_blockOf_le (R - 1)
    omega
  have hprodB_split :
      (∏ i ∈ Finset.range R, (B i : ℝ)) =
      (∏ i ∈ Finset.range (blockStart bR), (B i : ℝ)) * ζ ^ (R - blockStart bR) := by
    rw [← Finset.prod_range_mul_prod_Ico _ (le_of_lt hbs_lt_R)]
    congr 1
    calc
      ∏ i ∈ Finset.Ico (blockStart bR) R, (B i : ℝ)
          = ∏ _i ∈ Finset.Ico (blockStart bR) R, ζ := by
            refine Finset.prod_congr rfl fun i hi => ?_
            rw [Finset.mem_Ico] at hi
            have hbi : blockOf i = bR := by
              refine blockOf_eq_of_mem hi.1 ?_
              have hlt : R - 1 < blockStart (bR + 1) := by
                rw [hbR_def]
                exact lt_blockStart_succ_blockOf (R - 1)
              omega
            simp only [B, blockLevel, hbi, hζ_def, hK_def, hbR_def]
            push_cast
            rfl
      _ = ζ ^ (R - blockStart bR) := by simp
  have h2pow : (2 : ℝ) ^ blockStart bR ≤ (2 : ℝ) ^ R :=
    pow_le_pow_right₀ (by norm_num) (le_of_lt hbs_lt_R)
  have hprodB_pos : (0 : ℝ) < ∏ i ∈ Finset.range (blockStart bR), (B i : ℝ) :=
    Finset.prod_pos fun i _ => by exact_mod_cast B_pos i
  have hζ_cancel :
      ζ ^ (-(R : ℤ)) * (ζ ^ blockStart bR) = (ζ ^ (R - blockStart bR))⁻¹ := by
    rw [zpow_neg, zpow_natCast]
    have hsplit_pow : ζ ^ R = ζ ^ blockStart bR * ζ ^ (R - blockStart bR) := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hbs_lt_R)]
    rw [hsplit_pow, mul_inv]
    field_simp [hζ_pos.ne']
  calc
    ζ ^ (-(R : ℤ)) *
        ((∏ b ∈ I.filter (· < bR), (1 + ζ * ((16 : ℝ) ^ (b + 4))⁻¹) ^ (b + 4)) *
         (∏ b ∈ I.filter (fun b => ¬ b < bR), (1 + ζ * ((16 : ℝ) ^ (b + 4))⁻¹) ^ (b + 4)))
        ≤ ζ ^ (-(R : ℤ)) *
          (((2 : ℝ) ^ blockStart bR * ζ ^ blockStart bR /
            (∏ i ∈ Finset.range (blockStart bR), (B i : ℝ))) * (16 : ℝ) ^ K) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hsmall hlarge (Finset.prod_nonneg fun _ _ => by positivity) (by positivity)
    _ = (2 : ℝ) ^ blockStart bR * (16 : ℝ) ^ K *
          (ζ ^ (-(R : ℤ)) * ζ ^ blockStart bR) /
          (∏ i ∈ Finset.range (blockStart bR), (B i : ℝ)) := by ring
    _ = (2 : ℝ) ^ blockStart bR * (16 : ℝ) ^ K /
          ((∏ i ∈ Finset.range (blockStart bR), (B i : ℝ)) * ζ ^ (R - blockStart bR)) := by
          rw [hζ_cancel]
          field_simp [hprodB_pos.ne', hζ_pos.ne']
    _ = (2 : ℝ) ^ blockStart bR * (16 : ℝ) ^ K / (∏ i ∈ Finset.range R, (B i : ℝ)) := by
          rw [hprodB_split]
    _ ≤ (2 : ℝ) ^ R * (16 : ℝ) ^ K / (∏ i ∈ Finset.range R, (B i : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ (Finset.prod_nonneg fun i _ => by positivity)
          exact mul_le_mul_of_nonneg_right h2pow (by positivity)

end Erdos1101
