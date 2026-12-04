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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Finite-Dependency Method of Conditional Expectations

Given a sequence of nonempty finite choice spaces `α : ℕ → Type*` and a family of bad events
`E e` each depending only on a finite prefix `Fin (H e)`, we define the exact finite-average
conditional probability `condProb (H e) (E e) k pref` without invoking measure theory or infinite
product measures.

If the initial union bound satisfies `∑' e, condProb (H e) (E e) 0 Fin.elim0 < 1`, then step-by-step
finite averaging produces a deterministic infinite sequence `U : ∀ b : ℕ, α b` avoiding every bad
event `E e`.
-/

@[expose] public section

namespace Erdos1101

section ConditionalExpectation

variable {α : ℕ → Type*}

/-- A finite prefix of length `k` of a configuration in `∀ b : ℕ, α b`. -/
abbrev Prefix (α : ℕ → Type*) (k : ℕ) : Type _ :=
  ∀ b : Fin k, α b.1

/-- The unique empty prefix of length `0`. -/
def emptyPrefix : Prefix α 0 :=
  fun b => Fin.elim0 b

/-- Append one coordinate `x : α k` to a prefix of length `k`. -/
def snocPrefix {k : ℕ} (pref : Prefix α k) (x : α k) : Prefix α (k + 1) :=
  fun b =>
    if h : b.1 < k then
      pref ⟨b.1, h⟩
    else
      cast (congrArg α (show k = b.1 by omega)) x

/-- Restrict a prefix of length `k` to an earlier horizon `H ≤ k`. -/
def restrictPrefix {H k : ℕ} (h : H ≤ k) (pref : Prefix α k) : Prefix α H :=
  fun b => pref ⟨b.1, lt_of_lt_of_le b.2 h⟩

/-- Restrict a full sequence `U : ∀ b : ℕ, α b` to a finite horizon `k`. -/
def fullRestrict (U : ∀ b : ℕ, α b) (k : ℕ) : Prefix α k :=
  fun b => U b.1

/-- Concatenate a prefix `pref` of length `k ≤ H` with a tail extension on `Fin (H - k)`. -/
def appendPrefix {k H : ℕ} (hk : k ≤ H) (pref : Prefix α k)
    (ext : ∀ b : Fin (H - k), α (k + b.1)) : Prefix α H :=
  fun b =>
    if h : b.1 < k then
      pref ⟨b.1, h⟩
    else
      cast (congrArg α (show k + (b.1 - k) = b.1 by omega)) (ext ⟨b.1 - k, by omega⟩)

lemma snocPrefix_lt {k : ℕ} (pref : Prefix α k) (x : α k) {b : Fin (k + 1)} (h : b.1 < k) :
    snocPrefix pref x b = pref ⟨b.1, h⟩ := by
  simp [snocPrefix, h]

lemma snocPrefix_last {k : ℕ} (pref : Prefix α k) (x : α k) :
    snocPrefix pref x ⟨k, Nat.lt_succ_self k⟩ = x := by
  simp [snocPrefix]

lemma restrictPrefix_snocPrefix {H k : ℕ} (h : H ≤ k) (pref : Prefix α k) (x : α k) :
    restrictPrefix (Nat.le_succ_of_le h) (snocPrefix pref x) = restrictPrefix h pref := by
  funext b
  simp only [restrictPrefix, snocPrefix]
  have hlt : b.1 < k := lt_of_lt_of_le b.2 h
  simp [hlt]

lemma appendPrefix_self {H : ℕ} (pref : Prefix α H)
    (ext : ∀ b : Fin (H - H), α (H + b.1)) :
    appendPrefix le_rfl pref ext = pref := by
  funext b
  simp [appendPrefix, b.2]

/-- Splitting a tail extension on `Fin (H - k)` (for `k < H`) into its head coordinate in `α k`
and the remaining tail on `Fin (H - (k + 1))`. -/
def tailSplitEquiv {k H : ℕ} (hk : k < H) :
    (∀ b : Fin (H - k), α (k + b.1)) ≃
      α k × (∀ b : Fin (H - (k + 1)), α ((k + 1) + b.1)) where
  toFun ext :=
    ( cast (congrArg α (show k + 0 = k by omega)) (ext ⟨0, by omega⟩),
      fun b => cast (congrArg α (show k + (b.1 + 1) = (k + 1) + b.1 by omega))
        (ext ⟨b.1 + 1, by omega⟩) )
  invFun p b :=
    if h : b.1 = 0 then
      cast (congrArg α (show k = k + b.1 by omega)) p.1
    else
      cast (congrArg α (show (k + 1) + (b.1 - 1) = k + b.1 by omega)) (p.2 ⟨b.1 - 1, by omega⟩)
  left_inv ext := by
    funext b
    by_cases h : b.1 = 0
    · simp only [h, ↓reduceDIte, cast_cast]
      have hb : (⟨0, by omega⟩ : Fin (H - k)) = b := Fin.ext (by dsimp; omega)
      have heq : HEq (ext ⟨0, by omega⟩) (ext b) := by rw [hb]
      exact eq_of_heq ((cast_heq _ _).trans heq)
    · simp only [h, ↓reduceDIte, cast_cast]
      have hb : (⟨b.1 - 1 + 1, by omega⟩ : Fin (H - k)) = b := Fin.ext (by dsimp; omega)
      have heq : HEq (ext ⟨b.1 - 1 + 1, by omega⟩) (ext b) := by rw [hb]
      exact eq_of_heq ((cast_heq _ _).trans heq)
  right_inv p := by
    rcases p with ⟨x, ext'⟩
    ext
    · simp
    · rename_i b
      have hne : b.1 + 1 ≠ 0 := Nat.succ_ne_zero b.1
      simp only [hne, ↓reduceDIte, cast_cast]
      have hb : (⟨b.1 + 1 - 1, by omega⟩ : Fin (H - (k + 1))) = b := Fin.ext (by simp)
      have heq : HEq (ext' ⟨b.1 + 1 - 1, by omega⟩) (ext' b) := by rw [hb]
      exact eq_of_heq ((cast_heq _ _).trans heq)

lemma appendPrefix_tailSplitEquiv_symm {k H : ℕ} (hk : k < H) (pref : Prefix α k)
    (x : α k) (ext' : ∀ b : Fin (H - (k + 1)), α ((k + 1) + b.1)) :
    appendPrefix (le_of_lt hk) pref ((tailSplitEquiv hk).symm (x, ext')) =
    appendPrefix (Nat.succ_le_of_lt hk) (snocPrefix pref x) ext' := by
  funext b
  simp only [appendPrefix, tailSplitEquiv, Equiv.coe_fn_symm_mk]
  by_cases hlt : b.1 < k
  · have hlt1 : b.1 < k + 1 := Nat.lt_succ_of_lt hlt
    simp [hlt, hlt1, snocPrefix]
  · by_cases heq : b.1 = k
    · have hsub : b.1 - k = 0 := by omega
      have hlt1 : b.1 < k + 1 := by omega
      simp only [hlt, ↓reduceDIte, hsub, hlt1, snocPrefix, cast_cast]
    · have hsub : b.1 - k ≠ 0 := by omega
      have hlt1 : ¬ b.1 < k + 1 := by omega
      simp only [hlt, ↓reduceDIte, hsub, hlt1, cast_cast]
      have hfin : (⟨b.1 - k - 1, by omega⟩ : Fin (H - (k + 1))) = ⟨b.1 - (k + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hheq : HEq (ext' ⟨b.1 - k - 1, by omega⟩) (ext' ⟨b.1 - (k + 1), by omega⟩) := by
        rw [hfin]
      exact eq_of_heq (((cast_heq _ _).trans hheq).trans (cast_heq _ _).symm)

variable [∀ b, Fintype (α b)]

/-- Exact finite-average conditional probability of a horizon-`H` event `E` given a length-`k`
prefix `pref`. -/
noncomputable def condProb (H : ℕ) (E : Prefix α H → Prop) [DecidablePred E]
    (k : ℕ) (pref : Prefix α k) : ℝ :=
  if h : k ≤ H then
    ((Finset.univ.filter fun ext : ∀ b : Fin (H - k), α (k + b.1) =>
      E (appendPrefix h pref ext)).card : ℝ) /
    (Fintype.card (∀ b : Fin (H - k), α (k + b.1)) : ℝ)
  else
    if E (restrictPrefix (by omega) pref) then 1 else 0

lemma condProb_nonneg (H : ℕ) (E : Prefix α H → Prop) [DecidablePred E]
    (k : ℕ) (pref : Prefix α k) :
    0 ≤ condProb H E k pref := by
  unfold condProb
  split_ifs <;> positivity

lemma condProb_eq_zero_of_false (H : ℕ) (E : Prefix α H → Prop) [DecidablePred E]
    (hE : ∀ p, ¬ E p) (k : ℕ) (pref : Prefix α k) :
    condProb H E k pref = 0 := by
  unfold condProb
  split_ifs with h
  · simp [hE]
  · exact absurd ‹_› (hE _)
  · rfl

lemma condProb_eq_indicator_of_le {H k : ℕ} (hHk : H ≤ k)
    (E : Prefix α H → Prop) [DecidablePred E] (pref : Prefix α k) :
    condProb H E k pref = if E (restrictPrefix hHk pref) then 1 else 0 := by
  unfold condProb
  by_cases hkH : k ≤ H
  · rw [dite_eq_left_of_eq_true (eq_true hkH)]
    have hEq : k = H := le_antisymm hkH hHk
    subst hEq
    have hrest : restrictPrefix hHk pref = pref := by
      funext b; rfl
    rw [hrest]
    have hcard : Fintype.card (∀ b : Fin (k - k), α (k + b.1)) = 1 := by
      have : Unique (∀ b : Fin (k - k), α (k + b.1)) :=
        { default := fun b => absurd b.2 (by omega)
          uniq := fun f => by funext b; exact absurd b.2 (by omega) }
      exact Fintype.card_unique
    have hcongr :
        (Finset.univ.filter fun ext : ∀ b : Fin (k - k), α (k + b.1) =>
          E (appendPrefix hkH pref ext)) =
        (Finset.univ.filter fun _ : ∀ b : Fin (k - k), α (k + b.1) => E pref) := by
      ext ext
      simp [appendPrefix_self]
    rw [hcongr, hcard]
    by_cases hE : E pref
    · simp [hE, hcard]
    · simp [hE]
  · rw [dite_eq_right_of_eq_false (eq_false hkH)]

variable [∀ b, Nonempty (α b)]

lemma condProb_le_one (H : ℕ) (E : Prefix α H → Prop) [DecidablePred E]
    (k : ℕ) (pref : Prefix α k) :
    condProb H E k pref ≤ 1 := by
  unfold condProb
  split_ifs with h
  · have hpos : (0 : ℝ) < (Fintype.card (∀ b : Fin (H - k), α (k + b.1)) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    rw [div_le_one hpos]
    exact_mod_cast Finset.card_le_univ _
  · norm_num
  · norm_num

/-- One-step law of total expectation: averaging `condProb H E (k + 1) (snocPrefix pref x)` over
all `x : α k` recovers `condProb H E k pref`. -/
theorem condProb_avg_step (H : ℕ) (E : Prefix α H → Prop) [DecidablePred E]
    (k : ℕ) (pref : Prefix α k) :
    ((Fintype.card (α k) : ℝ)⁻¹) *
      ∑ x : α k, condProb H E (k + 1) (snocPrefix pref x) =
    condProb H E k pref := by
  have hcard_pos : (0 : ℝ) < (Fintype.card (α k) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := α k)
  by_cases hkH : k < H
  · have hle0 : k ≤ H := le_of_lt hkH
    have hle1 : k + 1 ≤ H := Nat.succ_le_of_lt hkH
    simp only [condProb, hle0, hle1, ↓reduceDIte]
    let e := tailSplitEquiv (α := α) hkH
    have hcard_prod :
        Fintype.card (∀ b : Fin (H - k), α (k + b.1)) =
        Fintype.card (α k) * Fintype.card (∀ b : Fin (H - (k + 1)), α ((k + 1) + b.1)) := by
      rw [Fintype.card_congr e, Fintype.card_prod]
    have hsum_card :
        (Finset.univ.filter fun ext : ∀ b : Fin (H - k), α (k + b.1) =>
          E (appendPrefix hle0 pref ext)).card =
        ∑ x : α k,
          (Finset.univ.filter fun ext' : ∀ b : Fin (H - (k + 1)), α ((k + 1) + b.1) =>
            E (appendPrefix hle1 (snocPrefix pref x) ext')).card := by
      have h1 :
          (Finset.univ.filter fun ext : ∀ b : Fin (H - k), α (k + b.1) =>
            E (appendPrefix hle0 pref ext)).card =
          (Finset.univ.filter fun p : α k × (∀ b : Fin (H - (k + 1)), α ((k + 1) + b.1)) =>
            E (appendPrefix hle0 pref (e.symm p))).card := by
        refine Finset.card_bij (fun ext _ => e ext) ?_ ?_ ?_
        · intro ext hext
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hext ⊢
          simpa using hext
        · intro a₁ _ a₂ _ h
          exact e.injective h
        · intro p hp
          refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact hp
      rw [h1]
      have h2 :
          (Finset.univ.filter fun p : α k × (∀ b : Fin (H - (k + 1)), α ((k + 1) + b.1)) =>
            E (appendPrefix hle0 pref (e.symm p))).card =
          ∑ p : α k × (∀ b : Fin (H - (k + 1)), α ((k + 1) + b.1)),
            if E (appendPrefix hle0 pref (e.symm p)) then 1 else 0 := by
        rw [Finset.card_filter]
      rw [h2, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun ext' _ => ?_
      rw [appendPrefix_tailSplitEquiv_symm hkH pref x ext']
    have htail_pos :
        (0 : ℝ) < (Fintype.card (∀ b : Fin (H - (k + 1)), α ((k + 1) + b.1)) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    rw [← Finset.sum_div, hcard_prod, Nat.cast_mul, hsum_card, Nat.cast_sum]
    field_simp [hcard_pos.ne', htail_pos.ne']
  · have hHk : H ≤ k := Nat.le_of_not_lt hkH
    have hHk1 : H ≤ k + 1 := Nat.le_succ_of_le hHk
    rw [condProb_eq_indicator_of_le hHk]
    have hcongr : ∀ x : α k,
        condProb H E (k + 1) (snocPrefix pref x) =
        if E (restrictPrefix hHk pref) then 1 else 0 := by
      intro x
      rw [condProb_eq_indicator_of_le hHk1, restrictPrefix_snocPrefix hHk pref x]
    simp_rw [hcongr, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_pos.ne']

/-- If `condProb H E k₀ pref ≤ C` uniformly over all length-`k₀` prefixes, then the unconditional
probability `condProb H E 0 emptyPrefix` is also at most `C`. -/
theorem condProb_zero_le_of_prefix_bound (H : ℕ) (E : Prefix α H → Prop) [DecidablePred E]
    (k₀ : ℕ) (C : ℝ) (hC : ∀ pref : Prefix α k₀, condProb H E k₀ pref ≤ C) :
    condProb H E 0 emptyPrefix ≤ C := by
  suffices h : ∀ j ≤ k₀, ∀ pref : Prefix α (k₀ - j), condProb H E (k₀ - j) pref ≤ C by
    have hcast : ∀ (m : ℕ) (hm : m = 0) (p : Prefix α m),
        (∀ q : Prefix α m, condProb H E m q ≤ C) → condProb H E 0 emptyPrefix ≤ C := by
      rintro _ rfl p hp
      exact hp emptyPrefix
    exact hcast (k₀ - k₀) (Nat.sub_self k₀) (fun b => absurd b.2 (by omega)) (h k₀ le_rfl)
  intro j hj
  induction j with
  | zero =>
    simpa using hC
  | succ j ih =>
    intro pref
    have hj' : j ≤ k₀ := Nat.le_of_succ_le hj
    have hsucc : k₀ - (j + 1) + 1 = k₀ - j := by omega
    rw [← condProb_avg_step H E (k₀ - (j + 1)) pref]
    have hcard_pos : (0 : ℝ) < (Fintype.card (α (k₀ - (j + 1))) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := α (k₀ - (j + 1)))
    have hle_each : ∀ x : α (k₀ - (j + 1)),
        condProb H E (k₀ - (j + 1) + 1) (snocPrefix pref x) ≤ C := by
      intro x
      have hcast : ∀ (m : ℕ) (hm : m = k₀ - j) (p : Prefix α m), condProb H E m p ≤ C := by
        rintro _ rfl p
        exact ih hj' p
      exact hcast _ hsucc (snocPrefix pref x)
    calc
      ((Fintype.card (α (k₀ - (j + 1))) : ℝ)⁻¹) *
          ∑ x : α (k₀ - (j + 1)), condProb H E (k₀ - (j + 1) + 1) (snocPrefix pref x)
          ≤ ((Fintype.card (α (k₀ - (j + 1))) : ℝ)⁻¹) *
            ∑ _x : α (k₀ - (j + 1)), C := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hle_each x)
                (by positivity)
      _ = C := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp [hcard_pos.ne']

/-- Finite-step Method of Conditional Expectations: if a family of finite-horizon events has total
unconditional probability strictly less than `1`, there exists a deterministic infinite
configuration avoiding every event in the family. -/
theorem exists_avoiding_all {ι : Type*}
    (H : ι → ℕ) (E : (e : ι) → Prefix α (H e) → Prop) [∀ e, DecidablePred (E e)]
    (hsumm : Summable fun e => condProb (H e) (E e) 0 emptyPrefix)
    (hlt : ∑' e, condProb (H e) (E e) 0 emptyPrefix < 1) :
    ∃ U : ∀ b : ℕ, α b, ∀ e : ι, ¬ E e (fullRestrict U (H e)) := by
  -- One-step choice lemma preserving summability and `< 1` potential
  have hstep :
      ∀ (k : ℕ) (pref : Prefix α k),
        Summable (fun e => condProb (H e) (E e) k pref) →
        ∑' e, condProb (H e) (E e) k pref < 1 →
        ∃ x : α k,
          Summable (fun e => condProb (H e) (E e) (k + 1) (snocPrefix pref x)) ∧
          ∑' e, condProb (H e) (E e) (k + 1) (snocPrefix pref x) < 1 := by
    intro k pref hs hsum_lt
    have hcard_pos : (0 : ℝ) < (Fintype.card (α k) : ℝ) := by
      exact_mod_cast Fintype.card_pos (α := α k)
    have hs_each : ∀ x : α k,
        Summable (fun e => condProb (H e) (E e) (k + 1) (snocPrefix pref x)) := by
      intro x
      refine (hs.mul_left (Fintype.card (α k) : ℝ)).of_nonneg_of_le
        (fun e => condProb_nonneg _ _ _ _) fun e => ?_
      have havg := condProb_avg_step (H e) (E e) k pref
      have hle_sum :
          condProb (H e) (E e) (k + 1) (snocPrefix pref x) ≤
          ∑ y : α k, condProb (H e) (E e) (k + 1) (snocPrefix pref y) :=
        Finset.single_le_sum (f := fun y => condProb (H e) (E e) (k + 1) (snocPrefix pref y))
          (fun y _ => condProb_nonneg _ _ _ _) (Finset.mem_univ x)
      have hmul :
          (Fintype.card (α k) : ℝ) * condProb (H e) (E e) k pref =
          ∑ y : α k, condProb (H e) (E e) (k + 1) (snocPrefix pref y) := by
        rw [← havg]
        field_simp [hcard_pos.ne']
      linarith
    have hsum_eq :
        ∑ x : α k, ∑' e, condProb (H e) (E e) (k + 1) (snocPrefix pref x) =
        (Fintype.card (α k) : ℝ) * ∑' e, condProb (H e) (E e) k pref := by
      rw [← Summable.tsum_finsetSum (fun x _ => hs_each x), ← tsum_mul_left]
      refine tsum_congr fun e => ?_
      have havg := condProb_avg_step (H e) (E e) k pref
      rw [← havg]
      field_simp [hcard_pos.ne']
    have hlt_sum :
        ∑ x : α k, ∑' e, condProb (H e) (E e) (k + 1) (snocPrefix pref x) <
        ∑ _x : α k, (1 : ℝ) := by
      rw [hsum_eq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      exact mul_lt_of_lt_one_right hcard_pos hsum_lt
    obtain ⟨x, _, hx_lt⟩ := Finset.exists_lt_of_sum_lt hlt_sum
    exact ⟨x, hs_each x, hx_lt⟩
  -- Recursively construct compatible prefixes `pref n` with invariant `Summable ∧ Φ < 1`
  let State (k : ℕ) :=
    { pref : Prefix α k //
      Summable (fun e => condProb (H e) (E e) k pref) ∧
      ∑' e, condProb (H e) (E e) k pref < 1 }
  let build : ∀ k : ℕ, State k := Nat.rec
    ⟨emptyPrefix, hsumm, hlt⟩
    (fun k st =>
      let hex := hstep k st.1 st.2.1 st.2.2
      ⟨snocPrefix st.1 (Classical.choose hex), Classical.choose_spec hex⟩)
  let U : ∀ b : ℕ, α b := fun b => (build (b + 1)).1 ⟨b, Nat.lt_succ_self b⟩
  have hcompat : ∀ n : ℕ, (build n).1 = fullRestrict U n := by
    intro n
    induction n with
    | zero =>
      funext b
      exact Fin.elim0 b
    | succ n ih =>
      funext b
      by_cases hlt_b : b.1 < n
      · change snocPrefix (build n).1 _ b = U b.1
        rw [snocPrefix_lt _ _ hlt_b, ih]
        rfl
      · have heq_b : b = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by dsimp; omega)
        subst heq_b
        rfl
  refine ⟨U, fun e hEe => ?_⟩
  have hspec := (build (H e)).2
  have hle : condProb (H e) (E e) (H e) (build (H e)).1 ≤
      ∑' e', condProb (H e') (E e') (H e) (build (H e)).1 :=
    hspec.1.le_tsum e (fun e' _ => condProb_nonneg _ _ _ _)
  have hind : condProb (H e) (E e) (H e) (build (H e)).1 = 1 := by
    rw [condProb_eq_indicator_of_le le_rfl]
    have hrest : restrictPrefix le_rfl (build (H e)).1 = fullRestrict U (H e) := by
      rw [hcompat (H e)]
      funext b; rfl
    simp [hrest, hEe]
  linarith [hspec.2]

end ConditionalExpectation

end Erdos1101
