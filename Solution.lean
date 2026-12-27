/-
Copyright 2026 The Formal Conjectures Authors.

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

public import Mathlib

/-!
# Erdős Problem 865 — Choi–Erdős–Szemerédi Upper Bound

Formalization of `Erdos865.erdos_865.variants.upper_bound` following
S. L. G. Choi, P. Erdős, and E. Szemerédi, *Some additive and multiplicative problems in
number theory*, Acta Arith. 27 (1975), 37–50 (Theorems 7 and 8).
-/

@[expose] public section

open Finset Filter Topology

namespace Erdos865

noncomputable def f (N k : ℕ) : ℕ :=
  sInf {m | ∀ A ⊆ Icc 1 N, A.card ≥ m →
    ∃ S ⊆ A, S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∈ A}

section Proof

/-! ### Part 1: Varnavides' 3-AP density lemma and Choi–Erdős–Szemerédi Theorem 7 -/

/-- If `S ⊆ range N` has density at least `δ > 0`, then for all sufficiently large `N` there exists
`a ∈ S` with at least `c * N` elements `b ∈ S \ {a}` whose midpoint `(a + b) / 2` lies in `S`. -/
private lemma varnavides_midpoint (δ : ℝ) (hδ : 0 < δ) :
    ∃ c > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ S ⊆ range N, δ * N ≤ (S.card : ℝ) →
      ∃ a ∈ S, c * N ≤ ((S.filter fun b ↦ b ≠ a ∧ 2 ∣ (a + b) ∧ (a + b) / 2 ∈ S).card : ℝ) := by
  set M : ℕ := max 3 (cornersTheoremBound (δ / 2 / 3))
  have hM3 : 3 ≤ M := le_max_left _ _
  have hMpos : (0 : ℝ) < M := by positivity
  have hMbound : cornersTheoremBound (δ / 2 / 3) ≤ M := le_max_right _ _
  refine ⟨δ ^ 2 / (64 * (M : ℝ) ^ 3), by positivity, Nat.ceil (16 * (M : ℝ) / δ) + 1, ?_⟩
  intro N hN S hSN hScard
  have hNreal : 16 * (M : ℝ) / δ ≤ N :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast (Nat.le_succ _).trans hN)
  have hNpos : (0 : ℝ) < N := by
    have : 0 < 16 * (M : ℝ) / δ := by positivity
    linarith
  set D : ℕ := ⌊δ * N / (8 * M)⌋₊
  have hD_le_real : (D : ℝ) ≤ δ * N / (8 * M) := Nat.floor_le (by positivity)
  have hD_ge_real : δ * N / (16 * M) ≤ (D : ℝ) := by
    have h1 : 2 ≤ δ * N / (8 * M) := by
      rw [le_div_iff₀ (by positivity)]
      have := (div_le_iff₀ hδ).mp hNreal
      linarith
    have h2 : δ * N / (8 * M) - 1 < D := Nat.sub_one_lt_floor _
    have hhalf : δ * N / (16 * M) = (δ * N / (8 * M)) / 2 := by ring
    linarith
  have h2MD : 2 * (M : ℝ) * D ≤ δ / 4 * N := by
    have h1 : (D : ℝ) * (8 * M) ≤ δ * N := (le_div_iff₀ (by positivity)).mp hD_le_real
    linarith
  have hMD_lt_N : M * D < N := by
    have hδ1 : δ ≤ 1 := by
      have hcard_le : (S.card : ℝ) ≤ N := by
        have := Finset.card_le_card hSN
        rw [Finset.card_range] at this
        exact_mod_cast this
      nlinarith
    have : (M : ℝ) * D < N := by nlinarith
    exact_mod_cast this
  set X : ℕ := N - M * D
  set P : Finset (ℕ × ℕ) := range X ×ˢ Icc 1 D
  let T : ℕ × ℕ → Finset ℕ := fun p ↦ (range M).filter fun j ↦ p.1 + j * p.2 ∈ S
  let G : Finset (ℕ × ℕ) := P.filter fun p ↦ δ / 2 * M ≤ ((T p).card : ℝ)
  -- Lower bound the sum of |T p| over p ∈ P by double counting elements of S ∩ [MD, N - MD).
  have hsum_ge : (D : ℝ) * M * (3 * δ / 4 * N) ≤ ∑ p ∈ P, ((T p).card : ℝ) := by
    have hnat : D * M * (S.filter fun s ↦ M * D ≤ s ∧ s < X).card ≤ ∑ p ∈ P, (T p).card := by
      rw [Finset.sum_product]
      have hinner : ∀ d ∈ Icc 1 D,
          M * (S.filter fun s ↦ M * D ≤ s ∧ s < X).card ≤ ∑ x ∈ range X, (T (x, d)).card := by
        intro d hd
        have hd_le : d ≤ D := (Finset.mem_Icc.mp hd).2
        calc M * (S.filter fun s ↦ M * D ≤ s ∧ s < X).card
            = ∑ _j ∈ range M, (S.filter fun s ↦ M * D ≤ s ∧ s < X).card := by
              rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
          _ ≤ ∑ j ∈ range M, ∑ x ∈ range X, if x + j * d ∈ S then 1 else 0 := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hj_lt : j < M := Finset.mem_range.mp hj
              have hjd : j * d ≤ M * D := Nat.mul_le_mul hj_lt.le hd_le
              rw [← Finset.card_filter]
              refine Finset.card_le_card_of_injOn (fun s ↦ s - j * d) ?_ ?_
              · intro s hs
                simp only [Finset.mem_coe, Finset.mem_filter] at hs ⊢
                refine ⟨Finset.mem_range.mpr (by omega), ?_⟩
                rw [Nat.sub_add_cancel (by omega)]
                exact hs.1
              · intro s₁ hs₁ s₂ hs₂ heq
                simp only [Finset.mem_coe, Finset.mem_filter] at hs₁ hs₂
                dsimp only at heq
                omega
          _ = ∑ x ∈ range X, (T (x, d)).card := by
              rw [Finset.sum_comm]
              simp only [T, Finset.card_filter]
      calc D * M * (S.filter fun s ↦ M * D ≤ s ∧ s < X).card
          = ∑ _d ∈ Icc 1 D, M * (S.filter fun s ↦ M * D ≤ s ∧ s < X).card := by
            rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul, mul_assoc]
        _ ≤ ∑ d ∈ Icc 1 D, ∑ x ∈ range X, (T (x, d)).card := Finset.sum_le_sum hinner
        _ = ∑ x ∈ range X, ∑ d ∈ Icc 1 D, (T (x, d)).card := Finset.sum_comm
    have hSmid : 3 * δ / 4 * N ≤ ((S.filter fun s ↦ M * D ≤ s ∧ s < X).card : ℝ) := by
      have hsub : S ⊆ (S.filter fun s ↦ M * D ≤ s ∧ s < X) ∪ range (M * D) ∪ Ico X N := by
        intro s hs
        have hsN : s < N := Finset.mem_range.mp (hSN hs)
        by_cases h1 : s < M * D
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_range.mpr h1))
        · by_cases h2 : s < X
          · exact Finset.mem_union_left _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hs, by omega, h2⟩))
          · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hsN⟩)
      have hcard_u : S.card ≤ (S.filter fun s ↦ M * D ≤ s ∧ s < X).card + M * D + M * D := by
        calc S.card
            ≤ ((S.filter fun s ↦ M * D ≤ s ∧ s < X) ∪ range (M * D) ∪ Ico X N).card :=
              Finset.card_le_card hsub
          _ ≤ ((S.filter fun s ↦ M * D ≤ s ∧ s < X) ∪ range (M * D)).card + (Ico X N).card :=
              Finset.card_union_le _ _
          _ ≤ (S.filter fun s ↦ M * D ≤ s ∧ s < X).card + (range (M * D)).card + (Ico X N).card :=
              Nat.add_le_add_right (Finset.card_union_le _ _) _
          _ = (S.filter fun s ↦ M * D ≤ s ∧ s < X).card + M * D + M * D := by
              rw [Finset.card_range, Nat.card_Ico]; omega
      have hcard_r : (S.card : ℝ) ≤
          ((S.filter fun s ↦ M * D ≤ s ∧ s < X).card : ℝ) + 2 * (M : ℝ) * D := by
        have : (S.card : ℝ) ≤
            ((S.filter fun s ↦ M * D ≤ s ∧ s < X).card : ℝ) + (M * D : ℕ) + (M * D : ℕ) := by
          exact_mod_cast hcard_u
        push_cast at this
        linarith
      linarith
    have hnat_r : (D : ℝ) * M * ((S.filter fun s ↦ M * D ≤ s ∧ s < X).card : ℝ) ≤
        ∑ p ∈ P, ((T p).card : ℝ) := by
      have := (Nat.cast_le (α := ℝ)).mpr hnat
      push_cast at this
      exact this
    have hDM_nonneg : (0 : ℝ) ≤ (D : ℝ) * M := by positivity
    nlinarith
  -- Upper bound the sum by splitting into good and bad pairs in P.
  have hsum_le : ∑ p ∈ P, ((T p).card : ℝ) ≤ (G.card : ℝ) * M + (N : ℝ) * D * (δ / 2 * M) := by
    have hsplit : ∑ p ∈ P, ((T p).card : ℝ) =
        ∑ p ∈ G, ((T p).card : ℝ) + ∑ p ∈ P \ G, ((T p).card : ℝ) := by
      rw [← Finset.sum_sdiff (s₁ := G) (s₂ := P) (Finset.filter_subset _ _), add_comm]
    rw [hsplit]
    have hG_le : ∑ p ∈ G, ((T p).card : ℝ) ≤ (G.card : ℝ) * M := by
      calc ∑ p ∈ G, ((T p).card : ℝ)
          ≤ ∑ _p ∈ G, (M : ℝ) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            have : (T p).card ≤ M := by
              calc (T p).card ≤ (range M).card := Finset.card_filter_le _ _
                _ = M := Finset.card_range M
            exact_mod_cast this
        _ = (G.card : ℝ) * M := by rw [Finset.sum_const, nsmul_eq_mul]
    have hB_le : ∑ p ∈ P \ G, ((T p).card : ℝ) ≤ (N : ℝ) * D * (δ / 2 * M) := by
      calc ∑ p ∈ P \ G, ((T p).card : ℝ)
          ≤ ∑ _p ∈ P \ G, (δ / 2 * M) := by
            refine Finset.sum_le_sum fun p hp ↦ ?_
            have hpP : p ∈ P := (Finset.mem_sdiff.mp hp).1
            have hpG : p ∉ G := (Finset.mem_sdiff.mp hp).2
            simp only [G, Finset.mem_filter, not_and, not_le] at hpG
            exact (hpG hpP).le
        _ = ((P \ G).card : ℝ) * (δ / 2 * M) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * D * (δ / 2 * M) := by
            gcongr
            have hPcard : (P \ G).card ≤ N * D := by
              calc (P \ G).card ≤ P.card := Finset.card_le_card Finset.sdiff_subset
                _ = X * D := by simp [P]
                _ ≤ N * D := Nat.mul_le_mul_right D (Nat.sub_le N (M * D))
            exact_mod_cast hPcard
    linarith
  have hG_card : δ / 4 * N * D ≤ (G.card : ℝ) := by
    have : (D : ℝ) * M * (3 * δ / 4 * N) ≤ (G.card : ℝ) * M + (N : ℝ) * D * (δ / 2 * M) :=
      hsum_ge.trans hsum_le
    nlinarith
  -- Every good pair produces a nontrivial 3-AP in S.
  let W : Finset (ℕ × ℕ) :=
    (S ×ˢ S).filter fun q ↦ q.1 ≠ q.2 ∧ 2 ∣ (q.1 + q.2) ∧ (q.1 + q.2) / 2 ∈ S
  have hG_to_W : ∀ p ∈ G, ∃ i ∈ range M, ∃ l ∈ range M, i ≠ l ∧
      (p.1 + i * p.2, p.1 + l * p.2) ∈ W := by
    intro p hp
    have hpP : p ∈ P := (Finset.mem_filter.mp hp).1
    have hpT : δ / 2 * M ≤ ((T p).card : ℝ) := (Finset.mem_filter.mp hp).2
    have hdp : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hpP).2).1
    have hnot : ¬ ThreeAPFree (T p : Set ℕ) :=
      roth_3ap_theorem_nat (δ / 2) (by positivity) hMbound (T p) (Finset.filter_subset _ _) hpT
    unfold ThreeAPFree at hnot
    push Not at hnot
    obtain ⟨i, hi, j, hj, l, hl, hadd, hne⟩ := hnot
    rw [Finset.mem_coe] at hi hj hl
    have hiM : i ∈ range M := (Finset.mem_filter.mp hi).1
    have hiS : p.1 + i * p.2 ∈ S := (Finset.mem_filter.mp hi).2
    have hjS : p.1 + j * p.2 ∈ S := (Finset.mem_filter.mp hj).2
    have hlM : l ∈ range M := (Finset.mem_filter.mp hl).1
    have hlS : p.1 + l * p.2 ∈ S := (Finset.mem_filter.mp hl).2
    have hil : i ≠ l := by
      intro heq
      apply hne
      omega
    refine ⟨i, hiM, l, hlM, hil, ?_⟩
    simp only [W, Finset.mem_filter, Finset.mem_product]
    refine ⟨⟨hiS, hlS⟩, ?_, ?_, ?_⟩
    · intro heq
      apply hil
      have : i * p.2 = l * p.2 := by omega
      exact Nat.eq_of_mul_eq_mul_right (by omega) this
    · refine ⟨p.1 + j * p.2, ?_⟩
      have h1 : i * p.2 + l * p.2 = 2 * (j * p.2) := by
        rw [← add_mul, hadd, two_mul, add_mul]
      omega
    · have h2 : (p.1 + i * p.2 + (p.1 + l * p.2)) / 2 = p.1 + j * p.2 := by
        have h1 : i * p.2 + l * p.2 = 2 * (j * p.2) := by
          rw [← add_mul, hadd, two_mul, add_mul]
        omega
      rw [h2]
      exact hjS
  -- Bound |G| ≤ M^2 * |W| via fiber counting over (i, l, a, b).
  have hG_le_W : G.card ≤ M * M * W.card := by
    let φ : (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) := fun p ↦
      if hp : p ∈ G then
        let i := (hG_to_W p hp).choose
        let h1 := (hG_to_W p hp).choose_spec
        let l := h1.2.choose
        ((i, l), (p.1 + i * p.2, p.1 + l * p.2))
      else ((0, 0), (0, 0))
    have hmaps : Set.MapsTo φ G (((range M ×ˢ range M) ×ˢ W : Finset _) : Set _) := by
      intro p hp
      have hp' : p ∈ G := hp
      simp only [φ, hp', ↓reduceDIte, Finset.mem_coe, Finset.mem_product]
      have h1 := (hG_to_W p hp').choose_spec
      have h2 := h1.2.choose_spec
      exact ⟨⟨h1.1, h2.1⟩, h2.2.2⟩
    have hinj : Set.InjOn φ G := by
      intro p₁ hp₁ p₂ hp₂ heq
      have hp₁' : p₁ ∈ G := hp₁
      have hp₂' : p₂ ∈ G := hp₂
      simp only [φ, hp₁', hp₂', ↓reduceDIte, Prod.mk.injEq] at heq
      obtain ⟨⟨hi_eq, hl_eq⟩, ha_eq, hb_eq⟩ := heq
      set i := (hG_to_W p₁ hp₁').choose
      set l := (hG_to_W p₁ hp₁').choose_spec.2.choose
      have hil : i ≠ l := (hG_to_W p₁ hp₁').choose_spec.2.choose_spec.2.1
      rw [← hi_eq] at ha_eq
      rw [← hl_eq] at hb_eq
      have hd_eq : p₁.2 = p₂.2 := by
        rcases lt_or_gt_of_ne hil with hlt | hgt
        · have hsub : (l - i) * p₁.2 = (l - i) * p₂.2 := by
            have h1 : i * p₁.2 ≤ l * p₁.2 := Nat.mul_le_mul_right _ hlt.le
            have h2 : i * p₂.2 ≤ l * p₂.2 := Nat.mul_le_mul_right _ hlt.le
            rw [Nat.sub_mul, Nat.sub_mul]
            omega
          exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hlt) hsub
        · have hsub : (i - l) * p₁.2 = (i - l) * p₂.2 := by
            have h1 : l * p₁.2 ≤ i * p₁.2 := Nat.mul_le_mul_right _ hgt.le
            have h2 : l * p₂.2 ≤ i * p₂.2 := Nat.mul_le_mul_right _ hgt.le
            rw [Nat.sub_mul, Nat.sub_mul]
            omega
          exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hgt) hsub
      have hx_eq : p₁.1 = p₂.1 := by rw [hd_eq] at ha_eq; omega
      exact Prod.ext hx_eq hd_eq
    have hcard := Finset.card_le_card_of_injOn φ hmaps hinj
    simpa [Finset.card_product, mul_assoc] using hcard
  -- Pigeonhole on W = ⋃_{a ∈ S} ({a} × S_a).
  have hW_sum : W.card =
      ∑ a ∈ S, (S.filter fun b ↦ b ≠ a ∧ 2 ∣ (a + b) ∧ (a + b) / 2 ∈ S).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    by_cases h : a ≠ b ∧ 2 ∣ (a + b) ∧ (a + b) / 2 ∈ S
    · have h' : b ≠ a ∧ 2 ∣ (a + b) ∧ (a + b) / 2 ∈ S := ⟨h.1.symm, h.2⟩
      simp [h, h']
    · have h' : ¬ (b ≠ a ∧ 2 ∣ (a + b) ∧ (a + b) / 2 ∈ S) := fun ⟨h1, h2⟩ ↦ h ⟨h1.symm, h2⟩
      simp [h, h']
  have hW_ge : δ ^ 2 / (64 * (M : ℝ) ^ 3) * (N : ℝ) ^ 2 ≤ (W.card : ℝ) := by
    have h1 : (G.card : ℝ) ≤ (M : ℝ) * M * W.card := by exact_mod_cast hG_le_W
    have h2 : δ / 4 * N * (δ * N / (16 * M)) ≤ (G.card : ℝ) := by
      have : 0 ≤ δ / 4 * N := by positivity
      nlinarith
    have h3 : δ ^ 2 / (64 * (M : ℝ)) * (N : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 * W.card := by
      calc δ ^ 2 / (64 * (M : ℝ)) * (N : ℝ) ^ 2
          = δ / 4 * N * (δ * N / (16 * M)) := by ring
        _ ≤ (G.card : ℝ) := h2
        _ ≤ (M : ℝ) * M * W.card := h1
        _ = (M : ℝ) ^ 2 * W.card := by ring
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h4 : δ ^ 2 * (N : ℝ) ^ 2 ≤ 64 * (M : ℝ) * ((M : ℝ) ^ 2 * W.card) := by
      have := (div_le_iff₀ (by positivity : (0 : ℝ) < 64 * M)).mp (by
        simpa [div_mul_eq_mul_div] using h3)
      linarith
    linarith
  -- By averaging over a ∈ S (with |S| ≤ N and S nonempty), some a achieves the bound.
  by_contra hcontra
  push Not at hcontra
  have hS_le_N : (S.card : ℝ) ≤ N := by
    have := Finset.card_le_card hSN
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hS_pos : 0 < S.card := by
    have : (0 : ℝ) < S.card := by nlinarith
    exact_mod_cast this
  have hW_lt : (W.card : ℝ) < (S.card : ℝ) * (δ ^ 2 / (64 * (M : ℝ) ^ 3) * N) := by
    rw [hW_sum, Nat.cast_sum]
    calc ∑ a ∈ S, ((S.filter fun b ↦ b ≠ a ∧ 2 ∣ (a + b) ∧ (a + b) / 2 ∈ S).card : ℝ)
        < ∑ _a ∈ S, (δ ^ 2 / (64 * (M : ℝ) ^ 3) * N) :=
          Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hS_pos) hcontra
      _ = (S.card : ℝ) * (δ ^ 2 / (64 * (M : ℝ) ^ 3) * N) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hW_lt2 : (W.card : ℝ) < δ ^ 2 / (64 * (M : ℝ) ^ 3) * (N : ℝ) ^ 2 := by
    have hpos_c : 0 < δ ^ 2 / (64 * (M : ℝ) ^ 3) * N := by positivity
    nlinarith
  linarith

/-- Iterative Varnavides (Choi–Erdős–Szemerédi Theorem 7): for any `r : ℕ` and `δ > 0`, every
sufficiently dense `S ⊆ range N` contains `r` distinct elements all of whose pairwise midpoints
lie in `S`. -/
private lemma ces_thm7_midpoints : ∀ r : ℕ, ∀ δ : ℝ, 0 < δ →
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ S ⊆ range N, δ * N ≤ (S.card : ℝ) →
      ∃ T ⊆ S, T.card = r ∧ ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 2 ∣ (x + y) ∧ (x + y) / 2 ∈ S
  | 0, _, _ => ⟨0, fun _ _ _ _ _ ↦ ⟨∅, Finset.empty_subset _, rfl, by simp⟩⟩
  | r + 1, δ, hδ => by
    obtain ⟨c, hc, N₁, hV⟩ := varnavides_midpoint δ hδ
    obtain ⟨N₂, hIH⟩ := ces_thm7_midpoints r c hc
    refine ⟨max N₁ N₂, fun N hN S hSN hScard ↦ ?_⟩
    obtain ⟨a, haS, hSa⟩ := hV N (le_trans (le_max_left _ _) hN) S hSN hScard
    set S' := S.filter fun b ↦ b ≠ a ∧ 2 ∣ (a + b) ∧ (a + b) / 2 ∈ S
    have hS'S : S' ⊆ S := Finset.filter_subset _ _
    obtain ⟨T', hT'S', hT'card, hT'mid⟩ :=
      hIH N (le_trans (le_max_right _ _) hN) S' (hS'S.trans hSN) hSa
    have ha_not_T' : a ∉ T' := fun haT' ↦ (Finset.mem_filter.mp (hT'S' haT')).2.1 rfl
    refine ⟨insert a T', Finset.insert_subset haS (hT'S'.trans hS'S), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem ha_not_T', hT'card]
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with rfl | hx' <;>
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · exact (hxy rfl).elim
      · exact (Finset.mem_filter.mp (hT'S' hy')).2.2
      · have h := (Finset.mem_filter.mp (hT'S' hx')).2.2
        rwa [Nat.add_comm]
      · have h := hT'mid x hx' y hy' hxy
        exact ⟨h.1, hS'S h.2⟩

/-- Corollary of Theorem 7: if `A ⊆ Icc 1 N` has at least `δ * N` elements `a` with `2 * a ∈ A`,
then for large `N`, `A` contains `k` distinct elements all of whose pairwise sums lie in `A`. -/
private lemma ces_thm7_of_doubles (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ A ⊆ Icc 1 N,
      δ * N ≤ ((A.filter fun a ↦ 2 * a ∈ A).card : ℝ) →
      ∃ S ⊆ A, S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∈ A := by
  obtain ⟨N₀, hmid⟩ := ces_thm7_midpoints k δ hδ
  refine ⟨max N₀ 1, fun N hN A hAN hcard ↦ ?_⟩
  set D := A.filter fun a ↦ 2 * a ∈ A
  have hDN : D ⊆ range N := by
    intro a ha
    have h2a : 2 * a ∈ A := (Finset.mem_filter.mp ha).2
    have h1 := Finset.mem_Icc.mp (hAN (Finset.mem_filter.mp ha).1)
    have h2 := Finset.mem_Icc.mp (hAN h2a)
    exact Finset.mem_range.mpr (by omega)
  obtain ⟨T, hTD, hTcard, hTmid⟩ := hmid N (le_trans (le_max_left _ _) hN) D hDN hcard
  refine ⟨T, hTD.trans (Finset.filter_subset _ _), hTcard, fun x hx y hy hxy ↦ ?_⟩
  obtain ⟨hdvd, hmD⟩ := hTmid x hx y hy hxy
  have h2mA : 2 * ((x + y) / 2) ∈ A := (Finset.mem_filter.mp hmD).2
  rwa [Nat.mul_div_cancel' hdvd] at h2mA

/-! ### Part 2: Property P, 2-adic chains, and Choi–Erdős–Szemerédi Theorem 8 -/

/-- A subset of `range L` with no two consecutive elements has size at most `(L + 1) / 2`. -/
private lemma card_no_consec_le : ∀ L : ℕ, ∀ I ⊆ range L,
    (∀ i ∈ I, i + 1 ∉ I) → I.card ≤ (L + 1) / 2
  | 0, I, hI, _ => by
      have : I = ∅ := Finset.subset_empty.mp (by simpa using hI)
      simp [this]
  | 1, I, hI, _ => by
      have := Finset.card_le_card hI
      simpa using this
  | L + 2, I, hI, hnc => by
      by_cases hL1 : L + 1 ∈ I
      · have hL0 : L ∉ I := fun hL ↦ hnc L hL hL1
        have hsub : I.erase (L + 1) ⊆ range L := by
          intro x hx
          have hxI : x ∈ I := Finset.mem_of_mem_erase hx
          have hxne : x ≠ L + 1 := Finset.ne_of_mem_erase hx
          have hxlt : x < L + 2 := Finset.mem_range.mp (hI hxI)
          have hxneL : x ≠ L := fun heq ↦ hL0 (heq ▸ hxI)
          exact Finset.mem_range.mpr (by omega)
        have hnc' : ∀ i ∈ I.erase (L + 1), i + 1 ∉ I.erase (L + 1) :=
          fun i hi hi1 ↦ hnc i (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hi1)
        have hrec := card_no_consec_le L (I.erase (L + 1)) hsub hnc'
        have hcard : I.card = (I.erase (L + 1)).card + 1 := (Finset.card_erase_add_one hL1).symm
        omega
      · have hsub : I ⊆ range (L + 1) := by
          intro x hx
          have hxlt : x < L + 2 := Finset.mem_range.mp (hI hx)
          have hxne : x ≠ L + 1 := fun heq ↦ hL1 (heq ▸ hx)
          exact Finset.mem_range.mpr (by omega)
        have hrec := card_no_consec_le (L + 1) I hsub hnc
        omega

/-- If `I ⊆ range (2 * r + 1)` has no consecutive elements and misses some even index `2 * s ≤ 2 * r`,
then `I.card ≤ r`. -/
private lemma card_no_consec_odd_miss_even : ∀ r : ℕ, ∀ I ⊆ range (2 * r + 1),
    (∀ i ∈ I, i + 1 ∉ I) → (∃ s ≤ r, 2 * s ∉ I) → I.card ≤ r
  | 0, I, hI, _, ⟨s, hs, hmiss⟩ => by
      have hs0 : s = 0 := by omega
      subst hs0
      have hIempty : I = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        have hxlt : x < 1 := Finset.mem_range.mp (hI hx)
        have hx0 : x = 0 := by omega
        exact hmiss (by simpa [hx0] using hx)
      simp [hIempty]
  | r + 1, I, hI, hnc, ⟨s, hs, hmiss⟩ => by
      by_cases htop : 2 * r + 2 ∈ I
      · have hprev : 2 * r + 1 ∉ I := fun h ↦ hnc (2 * r + 1) h htop
        have hsle : s ≤ r := by
          by_contra h
          have : s = r + 1 := by omega
          subst this
          exact hmiss (by rwa [mul_add, mul_one])
        have hsub : I.erase (2 * r + 2) ⊆ range (2 * r + 1) := by
          intro x hx
          have hxI : x ∈ I := Finset.mem_of_mem_erase hx
          have hxne : x ≠ 2 * r + 2 := Finset.ne_of_mem_erase hx
          have hxlt : x < 2 * (r + 1) + 1 := Finset.mem_range.mp (hI hxI)
          have hxne1 : x ≠ 2 * r + 1 := fun heq ↦ hprev (heq ▸ hxI)
          exact Finset.mem_range.mpr (by omega)
        have hnc' : ∀ i ∈ I.erase (2 * r + 2), i + 1 ∉ I.erase (2 * r + 2) :=
          fun i hi hi1 ↦ hnc i (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase hi1)
        have hmiss' : 2 * s ∉ I.erase (2 * r + 2) :=
          fun h ↦ hmiss (Finset.mem_of_mem_erase h)
        have hrec := card_no_consec_odd_miss_even r (I.erase (2 * r + 2)) hsub hnc' ⟨s, hsle, hmiss'⟩
        have hcard : I.card = (I.erase (2 * r + 2)).card + 1 := (Finset.card_erase_add_one htop).symm
        omega
      · have hsub : I ⊆ range (2 * r + 2) := by
          intro x hx
          have hxlt : x < 2 * (r + 1) + 1 := Finset.mem_range.mp (hI hx)
          have hxne : x ≠ 2 * r + 2 := fun heq ↦ htop (heq ▸ hx)
          exact Finset.mem_range.mpr (by omega)
        have hle := card_no_consec_le (2 * r + 2) I hsub hnc
        omega

/-- Number of integers `n ∈ Icc 1 N` whose 2-adic valuation `n.factorization 2` is even. -/
private def evenValCount (N : ℕ) : ℕ :=
  ((Icc 1 N).filter fun n ↦ Even (n.factorization 2)).card

private lemma evenValCount_rec (N : ℕ) :
    evenValCount N = (N + 1) / 2 + evenValCount (N / 4) := by
  unfold evenValCount
  have hdisj : Disjoint
      ((Icc 1 N).filter fun n ↦ Odd n)
      (((Icc 1 (N / 4)).filter fun m ↦ Even (m.factorization 2)).image (4 * ·)) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    have hodd : Odd n := (Finset.mem_filter.mp hn1).2
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hn2
    obtain ⟨t, ht⟩ := hodd
    omega
  have hunion : (Icc 1 N).filter (fun n ↦ Even (n.factorization 2)) =
      ((Icc 1 N).filter fun n ↦ Odd n) ∪
      (((Icc 1 (N / 4)).filter fun m ↦ Even (m.factorization 2)).image (4 * ·)) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, hev⟩
      by_cases h2 : 2 ∣ n
      · right
        have hvpos : 1 ≤ n.factorization 2 :=
          (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp (by simpa using h2)
        obtain ⟨t, ht⟩ := hev
        have hv2 : 2 ≤ n.factorization 2 := by omega
        have h4 : 4 ∣ n := by
          have := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr hv2
          simpa using this
        obtain ⟨m, rfl⟩ := h4
        refine ⟨m, ⟨⟨by omega, by omega⟩, ?_⟩, rfl⟩
        have hm0 : m ≠ 0 := by omega
        have h4eq : (4 * m).factorization 2 = 2 + m.factorization 2 := by
          have h4p : (4 : ℕ) = 2 ^ 2 := by norm_num
          rw [h4p, Nat.factorization_mul (by norm_num) hm0, Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
        rw [h4eq] at ht
        exact ⟨t - 1, by omega⟩
      · left
        exact ⟨⟨hn1, hnN⟩, Nat.odd_iff.mpr (by omega)⟩
    · rintro (⟨⟨hn1, hnN⟩, hodd⟩ | ⟨m, ⟨⟨hm1, hmN⟩, hev⟩, rfl⟩)
      · refine ⟨⟨hn1, hnN⟩, ?_⟩
        have hndvd : ¬ (2 ∣ n) := by obtain ⟨t, rfl⟩ := hodd; omega
        rw [Nat.factorization_eq_zero_of_not_dvd hndvd]
        exact ⟨0, rfl⟩
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        have h4eq : (4 * m).factorization 2 = 2 + m.factorization 2 := by
          have h4p : (4 : ℕ) = 2 ^ 2 := by norm_num
          rw [h4p, Nat.factorization_mul (by norm_num) (by omega), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same]
        rw [h4eq]
        exact even_two.add hev
  rw [hunion, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (fun a b h ↦ by omega)]
  congr 1
  have hodd_eq : ((Icc 1 N).filter fun n ↦ Odd n) = (range ((N + 1) / 2)).image (fun t ↦ 2 * t + 1) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hn1, hnN⟩, ⟨t, rfl⟩⟩
      exact ⟨t, by omega, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨by omega, by omega⟩, ⟨t, rfl⟩⟩
  rw [hodd_eq, Finset.card_image_of_injective _ (fun a b h ↦ by omega), Finset.card_range]

private lemma three_mul_evenValCount_le (N : ℕ) (hN : 1 ≤ N) :
    3 * evenValCount N ≤ 2 * N + Nat.log 2 N + 1 := by
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    by_cases h4 : N < 4
    · have h0 : evenValCount 0 = 0 := by simp [evenValCount]
      rw [evenValCount_rec]
      have hdiv0 : N / 4 = 0 := by omega
      rw [hdiv0, h0, add_zero]
      interval_cases N <;> norm_num
    · rw [evenValCount_rec]
      have hrec := ih (N / 4) (by omega) (by omega)
      have hlog : Nat.log 2 (N / 4) + 2 ≤ Nat.log 2 N := by
        have h1 : 2 ^ (Nat.log 2 (N / 4) + 2) = 4 * 2 ^ Nat.log 2 (N / 4) := by ring
        have h2 : 2 ^ Nat.log 2 (N / 4) ≤ N / 4 := Nat.pow_log_le_self 2 (by omega)
        exact Nat.le_log_of_pow_le (by norm_num) (by omega)
      omega

/-- Chain length of an odd integer `x` inside `Icc 1 N`: the number of `i` with `2^i * x ≤ N`. -/
private def chainLen (N x : ℕ) : ℕ :=
  ((range (N + 1)).filter fun i ↦ 2 ^ i * x ≤ N).card

private lemma mem_chain_iff {N x i : ℕ} (hx : 1 ≤ x) :
    i ∈ (range (N + 1)).filter (fun j ↦ 2 ^ j * x ≤ N) ↔ i < chainLen N x := by
  have hmono : ∀ a b, a ≤ b → 2 ^ b * x ≤ N → 2 ^ a * x ≤ N := by
    intro a b hab hb
    calc 2 ^ a * x ≤ 2 ^ b * x := Nat.mul_le_mul_right x (Nat.pow_le_pow_right (by norm_num) hab)
      _ ≤ N := hb
  have hlt_bound : ∀ j, 2 ^ j * x ≤ N → j < N + 1 := by
    intro j hj
    have hpow : j < 2 ^ j := Nat.lt_two_pow_self
    have : 2 ^ j ≤ N := le_trans (Nat.le_mul_of_pos_right _ hx) hj
    omega
  have heq : (range (N + 1)).filter (fun j ↦ 2 ^ j * x ≤ N) = range (chainLen N x) := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      rw [Finset.mem_range]
      have hjN : 2 ^ j * x ≤ N := (Finset.mem_filter.mp hj).2
      have hsub : range (j + 1) ⊆ (range (N + 1)).filter (fun a ↦ 2 ^ a * x ≤ N) := by
        intro a ha
        have haj : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        have haN : 2 ^ a * x ≤ N := hmono a j haj hjN
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt_bound a haN), haN⟩
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_range] at hcard
      exact hcard
    · rw [Finset.card_range]; rfl
  rw [heq, Finset.mem_range]

private lemma chainLen_eq_of_bounds {N x r : ℕ} (hx : 1 ≤ x)
    (hlo : N < 2 * 4 ^ r * x) (hhi : 4 ^ r * x ≤ N) :
    chainLen N x = 2 * r + 1 := by
  have h1 : 2 ^ (2 * r) * x ≤ N := by
    have : (2 : ℕ) ^ (2 * r) = 4 ^ r := by rw [pow_mul]; norm_num
    rw [this]; exact hhi
  have h2 : ¬ (2 ^ (2 * r + 1) * x ≤ N) := by
    have : (2 : ℕ) ^ (2 * r + 1) = 2 * 4 ^ r := by rw [pow_succ', pow_mul]; norm_num
    rw [this]; omega
  have hmem1 : 2 * r < chainLen N x := by
    rw [← mem_chain_iff hx, Finset.mem_filter, Finset.mem_range]
    refine ⟨?_, h1⟩
    have hpow : 2 * r < 2 ^ (2 * r) := Nat.lt_two_pow_self
    have : 2 ^ (2 * r) ≤ N := le_trans (Nat.le_mul_of_pos_right _ hx) h1
    omega
  have hmem2 : ¬ (2 * r + 1 < chainLen N x) := by
    rw [← mem_chain_iff hx, Finset.mem_filter]
    exact fun h ↦ h2 h.2
  omega

/-- The sum of `(chainLen N x + 1) / 2` over all odd `x ∈ Icc 1 N` equals `evenValCount N`. -/
private lemma sum_chainLen_eq_evenValCount (N : ℕ) :
    ∑ x ∈ (Icc 1 N).filter Odd, (chainLen N x + 1) / 2 = evenValCount N := by
  unfold evenValCount
  have hbi : ((Icc 1 N).filter fun n ↦ Even (n.factorization 2)).card =
      ∑ x ∈ (Icc 1 N).filter Odd,
        (((Icc 1 N).filter fun n ↦ Even (n.factorization 2)).filter
          fun n ↦ n / 2 ^ (n.factorization 2) = x).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext n
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro ⟨⟨hn1, hnN⟩, hev⟩
        set x := n / 2 ^ (n.factorization 2)
        have hdvd : 2 ^ (n.factorization 2) ∣ n := Nat.ordProj_dvd n 2
        have hxpos : 1 ≤ x := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by positivity)
        have hxle : x ≤ N := le_trans (Nat.div_le_self n _) hnN
        have hxodd : Odd x := by
          rw [Nat.odd_iff]
          by_contra h2
          have h2dvd : 2 ∣ x := by omega
          have hpow1 : 2 ^ (n.factorization 2 + 1) ∣ n := by
            obtain ⟨t, ht⟩ := h2dvd
            refine ⟨t, ?_⟩
            have hmul := Nat.mul_div_cancel' hdvd
            rw [pow_succ, mul_assoc, ← ht]
            exact hmul.symm
          have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hpow1
          omega
        exact ⟨x, ⟨⟨hxpos, hxle⟩, hxodd⟩, ⟨⟨hn1, hnN⟩, hev⟩, rfl⟩
      · rintro ⟨_, _, h, _⟩
        exact h
    · intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      exact hne ((Finset.mem_filter.mp hn1).2.symm.trans (Finset.mem_filter.mp hn2).2)
  rw [hbi]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
  have hxodd : Odd x := (Finset.mem_filter.mp hx).2
  have h2ndvd : ¬ (2 ∣ x) := by obtain ⟨t, rfl⟩ := hxodd; omega
  have hcard_eq : (((Icc 1 N).filter fun n ↦ Even (n.factorization 2)).filter
        fun n ↦ n / 2 ^ (n.factorization 2) = x).card =
      ((range ((chainLen N x + 1) / 2)).image fun s ↦ 2 ^ (2 * s) * x).card := by
    congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨⟨hn1, hnN⟩, ⟨s, hs⟩⟩, hdiv⟩
      refine ⟨s, ?_, ?_⟩
      · have h2s : 2 * s < chainLen N x := by
          rw [← mem_chain_iff hx1, Finset.mem_filter, Finset.mem_range]
          have hmul : 2 ^ (2 * s) * x = n := by
            have hdvd : 2 ^ (n.factorization 2) ∣ n := Nat.ordProj_dvd n 2
            have h2s_eq : 2 * s = n.factorization 2 := by omega
            rw [h2s_eq, ← hdiv, Nat.mul_div_cancel' hdvd]
          refine ⟨?_, by omega⟩
          have hpow : 2 * s < 2 ^ (2 * s) := Nat.lt_two_pow_self
          have : 2 ^ (2 * s) ≤ N := le_trans (Nat.le_mul_of_pos_right _ hx1) (by omega)
          omega
        omega
      · have hdvd : 2 ^ (n.factorization 2) ∣ n := Nat.ordProj_dvd n 2
        have h2s_eq : 2 * s = n.factorization 2 := by omega
        rw [h2s_eq, ← hdiv, Nat.mul_div_cancel' hdvd]
    · rintro ⟨s, hs, rfl⟩
      have h2s_lt : 2 * s < chainLen N x := by omega
      have hleN : 2 ^ (2 * s) * x ≤ N :=
        (Finset.mem_filter.mp ((mem_chain_iff hx1).mpr h2s_lt)).2
      have hv : (2 ^ (2 * s) * x).factorization 2 = 2 * s := by
        rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd h2ndvd, add_zero]
      have h1le : 1 ≤ 2 ^ (2 * s) * x := Nat.mul_pos (by positivity) hx1
      refine ⟨⟨⟨h1le, hleN⟩, ⟨s, by omega⟩⟩, ?_⟩
      rw [hv, Nat.mul_div_cancel_left _ (by positivity)]
  rw [hcard_eq, Finset.card_image_of_injective _ (fun a b h ↦ by
    have hpow : 2 ^ (2 * a) = 2 ^ (2 * b) := Nat.eq_of_mul_eq_mul_right (by omega) h
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 2) hpow
    omega), Finset.card_range]

private def badOdds (N : ℕ) (B : Finset ℕ) : Finset ℕ :=
  ((Icc 1 N).filter Odd).filter fun x ↦
    Odd (chainLen N x) ∧ ∃ s ∈ range (chainLen N x), 2 * s < chainLen N x ∧ 2 ^ (2 * s) * x ∉ B

private def candU (k N : ℕ) : Finset ℕ :=
  (Icc 1 N).filter fun x ↦
    Odd x ∧ N < 2 * 4 ^ (k - 1) * x ∧ 4 * 4 ^ (k - 1) * x ≤ 3 * N

/-- For a Property-P subset `B ⊆ Icc 1 N`, the number of odd `x ∈ Icc 1 N` with odd chain length
`chainLen N x = 2 * r + 1` that miss some even power `2^(2*s) * x` in `B` is at most
`evenValCount N - B.card`. -/
private lemma card_bad_odd_le (N : ℕ) (B : Finset ℕ) (hBN : B ⊆ Icc 1 N)
    (hP : ∀ a ∈ B, 2 * a ∉ B) :
    B.card + (badOdds N B).card ≤ evenValCount N := by
  set Bad := badOdds N B
  rw [← sum_chainLen_eq_evenValCount N]
  have hBsum : B.card = ∑ x ∈ (Icc 1 N).filter Odd,
      (B.filter fun n ↦ n / 2 ^ (n.factorization 2) = x).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext n
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · intro hnB
        have ⟨hn1, hnN⟩ := Finset.mem_Icc.mp (hBN hnB)
        set x := n / 2 ^ (n.factorization 2)
        have hdvd : 2 ^ (n.factorization 2) ∣ n := Nat.ordProj_dvd n 2
        have hxpos : 1 ≤ x := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by positivity)
        have hxle : x ≤ N := le_trans (Nat.div_le_self n _) hnN
        have hxodd : Odd x := by
          rw [Nat.odd_iff]
          by_contra h2
          have h2dvd : 2 ∣ x := by omega
          have hpow1 : 2 ^ (n.factorization 2 + 1) ∣ n := by
            obtain ⟨t, ht⟩ := h2dvd
            refine ⟨t, ?_⟩
            have hmul := Nat.mul_div_cancel' hdvd
            rw [pow_succ, mul_assoc, ← ht]
            exact hmul.symm
          have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hpow1
          omega
        exact ⟨x, ⟨⟨hxpos, hxle⟩, hxodd⟩, hnB, rfl⟩
      · rintro ⟨_, _, h, _⟩
        exact h
    · intro x₁ _ x₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      exact hne ((Finset.mem_filter.mp hn1).2.symm.trans (Finset.mem_filter.mp hn2).2)
  rw [hBsum]
  have hBad_sum : Bad.card = ∑ x ∈ (Icc 1 N).filter Odd, if x ∈ Bad then 1 else 0 := by
    rw [← Finset.card_filter]
    congr 1
    ext x
    simp [Bad, badOdds]
  rw [hBad_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx ↦ ?_
  have hx1 : 1 ≤ x := (Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1).1
  have hxodd : Odd x := (Finset.mem_filter.mp hx).2
  have h2ndvd : ¬ (2 ∣ x) := by obtain ⟨t, rfl⟩ := hxodd; omega
  set I := (range (chainLen N x)).filter fun i ↦ 2 ^ i * x ∈ B
  have hcard_eq : (B.filter fun n ↦ n / 2 ^ (n.factorization 2) = x).card = I.card := by
    refine Finset.card_bij (fun n _ ↦ n.factorization 2) ?_ ?_ ?_
    · intro n hn
      have hnB : n ∈ B := (Finset.mem_filter.mp hn).1
      have hdiv : n / 2 ^ (n.factorization 2) = x := (Finset.mem_filter.mp hn).2
      have ⟨hn1, hnN⟩ := Finset.mem_Icc.mp (hBN hnB)
      have hdvd : 2 ^ (n.factorization 2) ∣ n := Nat.ordProj_dvd n 2
      have hmul : 2 ^ (n.factorization 2) * x = n := by rw [← hdiv, Nat.mul_div_cancel' hdvd]
      refine Finset.mem_filter.mpr ⟨?_, by rwa [hmul]⟩
      rw [Finset.mem_range, ← mem_chain_iff hx1, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, by omega⟩
      have hpow : n.factorization 2 < 2 ^ (n.factorization 2) := Nat.lt_two_pow_self
      have : 2 ^ (n.factorization 2) ≤ N := le_trans (Nat.le_mul_of_pos_right _ hx1) (by omega)
      omega
    · intro n₁ hn₁ n₂ hn₂ heq
      have hdiv₁ := (Finset.mem_filter.mp hn₁).2
      have hdiv₂ := (Finset.mem_filter.mp hn₂).2
      have hmul₁ := Nat.mul_div_cancel' (Nat.ordProj_dvd n₁ 2)
      have hmul₂ := Nat.mul_div_cancel' (Nat.ordProj_dvd n₂ 2)
      rw [← hmul₁, ← hmul₂, hdiv₁, hdiv₂, heq]
    · intro i hi
      have hiL : i < chainLen N x := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hiB : 2 ^ i * x ∈ B := (Finset.mem_filter.mp hi).2
      have hv : (2 ^ i * x).factorization 2 = i := by
        rw [Nat.factorization_mul (by positivity) (by omega), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd h2ndvd, add_zero]
      refine ⟨2 ^ i * x, Finset.mem_filter.mpr ⟨hiB, ?_⟩, hv⟩
      rw [hv, Nat.mul_div_cancel_left _ (by positivity)]
  have hnc : ∀ i ∈ I, i + 1 ∉ I := by
    intro i hi hi1
    have h1 : 2 ^ i * x ∈ B := (Finset.mem_filter.mp hi).2
    have h2 : 2 ^ (i + 1) * x ∈ B := (Finset.mem_filter.mp hi1).2
    have heq : 2 ^ (i + 1) * x = 2 * (2 ^ i * x) := by rw [pow_succ', mul_assoc]
    rw [heq] at h2
    exact hP _ h1 h2
  rw [hcard_eq]
  by_cases hbad : x ∈ Bad
  · simp only [hbad, ↓reduceIte]
    obtain ⟨⟨r, hr⟩, s, _, hs_lt, hs_notB⟩ := (Finset.mem_filter.mp hbad).2
    have hIsub : I ⊆ range (2 * r + 1) := by rw [← hr]; exact Finset.filter_subset _ _
    have hmiss : ∃ s' ≤ r, 2 * s' ∉ I :=
      ⟨s, by omega, fun h ↦ hs_notB (Finset.mem_filter.mp h).2⟩
    have hle := card_no_consec_odd_miss_even r I hIsub hnc hmiss
    omega
  · simp only [hbad, ↓reduceIte, add_zero]
    exact card_no_consec_le (chainLen N x) I (Finset.filter_subset _ _) hnc

/-- Greedy construction of `k` elements `b_0 < b_1 < ... < b_{k-1}` in a Property-P set `B`
with all pairwise sums in `B`, provided `Bad` is small compared to the candidate set `U`. -/
private lemma exists_k_clique_of_small_bad (k N : ℕ) (hk : 1 ≤ k) (B : Finset ℕ)
    (hsmall : k * (badOdds N B).card < (candU k N).card) :
    ∃ S ⊆ B, S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∈ B := by
  set Bad := badOdds N B
  set U := candU k N
  have hU_mem : ∀ x ∈ U, 1 ≤ x ∧ Odd x ∧ N < 2 * 4 ^ (k - 1) * x ∧ 4 * 4 ^ (k - 1) * x ≤ 3 * N := by
    intro x hx
    have h1 := Finset.mem_filter.mp hx
    exact ⟨(Finset.mem_Icc.mp h1.1).1, h1.2⟩
  -- Build a function g : Fin m → ℕ inductively for m ≤ k such that g i ∈ U,
  -- 4^i * g i ∈ B, and for i < j, 4^i * g i + 4^j * g j ∈ B.
  have hbuild : ∀ m ≤ k, ∃ g : Fin m → ℕ,
      (∀ i : Fin m, g i ∈ U) ∧
      (∀ i : Fin m, 4 ^ (i : ℕ) * g i ∈ B) ∧
      (∀ i j : Fin m, (i : ℕ) < (j : ℕ) → 4 ^ (i : ℕ) * g i + 4 ^ (j : ℕ) * g j ∈ B) := by
    intro m hm
    induction m with
    | zero =>
      exact ⟨Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ m ih =>
      obtain ⟨g, hgU, hgB, hgsum⟩ := ih (Nat.le_of_succ_le hm)
      -- Forbidden choices of x ∈ U for the m-th index:
      -- x ∈ Bad, or for some i : Fin m, g i + 4^(m - i) * x ∈ Bad.
      let Forb : Finset ℕ :=
        (U.filter fun x ↦ x ∈ Bad) ∪
        Finset.biUnion Finset.univ (fun i : Fin m ↦
          U.filter fun x ↦ g i + 4 ^ (m - (i : ℕ)) * x ∈ Bad)
      have hForb_le : Forb.card ≤ (m + 1) * Bad.card := by
        calc Forb.card
            ≤ (U.filter fun x ↦ x ∈ Bad).card +
              (Finset.biUnion Finset.univ (fun i : Fin m ↦
                U.filter fun x ↦ g i + 4 ^ (m - (i : ℕ)) * x ∈ Bad)).card :=
              Finset.card_union_le _ _
          _ ≤ Bad.card + ∑ i : Fin m,
                (U.filter fun x ↦ g i + 4 ^ (m - (i : ℕ)) * x ∈ Bad).card := by
              refine Nat.add_le_add ?_ Finset.card_biUnion_le
              exact Finset.card_le_card (fun x hx ↦ (Finset.mem_filter.mp hx).2)
          _ ≤ Bad.card + ∑ _i : Fin m, Bad.card := by
              refine Nat.add_le_add_left (Finset.sum_le_sum fun i _ ↦ ?_) _
              refine Finset.card_le_card_of_injOn (fun x ↦ g i + 4 ^ (m - (i : ℕ)) * x) ?_ ?_
              · intro x hx
                exact (Finset.mem_filter.mp hx).2
              · intro x₁ _ x₂ _ heq
                dsimp only at heq
                have hmul : 4 ^ (m - (i : ℕ)) * x₁ = 4 ^ (m - (i : ℕ)) * x₂ := by omega
                exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul
          _ = (m + 1) * Bad.card := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; ring
      have hForb_lt : Forb.card < U.card := by
        have : (m + 1) * Bad.card ≤ k * Bad.card := Nat.mul_le_mul_right _ hm
        omega
      have hnonempty : (U \ Forb).Nonempty := by
        rw [Finset.nonempty_iff_ne_empty]
        intro hemp
        have hsub : U ⊆ Forb := Finset.sdiff_eq_empty_iff_subset.mp hemp
        have := Finset.card_le_card hsub
        omega
      obtain ⟨xm, hxm⟩ := hnonempty
      have hxmU : xm ∈ U := (Finset.mem_sdiff.mp hxm).1
      have hxmNotForb : xm ∉ Forb := (Finset.mem_sdiff.mp hxm).2
      have hxmNotBad : xm ∉ Bad := fun h ↦
        hxmNotForb (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxmU, h⟩))
      have hxmSumNotBad : ∀ i : Fin m, g i + 4 ^ (m - (i : ℕ)) * xm ∉ Bad := fun i h ↦
        hxmNotForb (Finset.mem_union_right _
          (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hxmU, h⟩⟩))
      -- Verify 4^m * xm ∈ B.
      have hxmB : 4 ^ m * xm ∈ B := by
        obtain ⟨hxm1, hxmOdd, hlo, hhi⟩ := hU_mem xm hxmU
        have hhi' : 4 ^ (k - 1) * xm ≤ N := by nlinarith
        have hL : chainLen N xm = 2 * (k - 1) + 1 := chainLen_eq_of_bounds hxm1 hlo hhi'
        by_contra hnotB
        apply hxmNotBad
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hxmU).1, hxmOdd⟩,
          ⟨k - 1, hL⟩, m, Finset.mem_range.mpr (by omega), by omega, ?_⟩
        have hpow : (2 : ℕ) ^ (2 * m) = 4 ^ m := by rw [pow_mul]; norm_num
        rwa [hpow]
      -- Verify 4^i * g i + 4^m * xm ∈ B for all i < m.
      have hxmSumB : ∀ i : Fin m, 4 ^ (i : ℕ) * g i + 4 ^ m * xm ∈ B := by
        intro i
        set y := g i + 4 ^ (m - (i : ℕ)) * xm
        have hsum_eq : 4 ^ (i : ℕ) * g i + 4 ^ m * xm = 4 ^ (i : ℕ) * y := by
          have hpow : 4 ^ m = 4 ^ (i : ℕ) * 4 ^ (m - (i : ℕ)) := by
            rw [← pow_add, Nat.add_sub_cancel' i.isLt.le]
          rw [hpow, mul_add, mul_assoc]
        rw [hsum_eq]
        obtain ⟨hgi1, hgiOdd, _, hgiHi⟩ := hU_mem (g i) (hgU i)
        obtain ⟨hxm1, _, hxmLo, hxmHi⟩ := hU_mem xm hxmU
        have hyOdd : Odd y := by
          obtain ⟨t, ht⟩ := hgiOdd
          have h4dvd : 2 ∣ 4 ^ (m - (i : ℕ)) := by
            have hpos : 1 ≤ m - (i : ℕ) := by omega
            have : 4 ^ (m - (i : ℕ)) = 4 * 4 ^ (m - (i : ℕ) - 1) := by
              rw [← pow_succ', Nat.sub_add_cancel hpos]
            rw [this]
            exact ⟨2 * 4 ^ (m - (i : ℕ) - 1), by ring⟩
          obtain ⟨u, hu⟩ := h4dvd
          refine ⟨t + u * xm, ?_⟩
          simp only [y, ht, hu]; ring
        set r := k - 1 - (m - (i : ℕ))
        have hr_add : r + (m - (i : ℕ)) = k - 1 := by omega
        have hpow_split : 4 ^ (k - 1) = 4 ^ r * 4 ^ (m - (i : ℕ)) := by
          rw [← pow_add, hr_add]
        have hyLo : N < 2 * 4 ^ r * y := by
          have h1 : 2 * 4 ^ (k - 1) * xm = 2 * 4 ^ r * (4 ^ (m - (i : ℕ)) * xm) := by
            rw [hpow_split]; ring
          have h2 : 4 ^ (m - (i : ℕ)) * xm ≤ y := Nat.le_add_left _ _
          calc N < 2 * 4 ^ (k - 1) * xm := hxmLo
            _ = 2 * 4 ^ r * (4 ^ (m - (i : ℕ)) * xm) := h1
            _ ≤ 2 * 4 ^ r * y := Nat.mul_le_mul_left _ h2
        have hyHi : 4 ^ r * y ≤ N := by
          have h4ge : 4 ≤ 4 ^ (m - (i : ℕ)) := by
            calc 4 = 4 ^ 1 := (pow_one 4).symm
              _ ≤ 4 ^ (m - (i : ℕ)) := Nat.pow_le_pow_right (by norm_num) (by omega)
          have h1 : 4 * 4 ^ (k - 1) * g i ≤ 3 * N := hgiHi
          have h2 : 4 * 4 ^ (k - 1) * xm ≤ 3 * N := hxmHi
          have h3 : 4 * 4 ^ r * g i ≤ 4 ^ r * 4 ^ (m - (i : ℕ)) * g i := by
            have := Nat.mul_le_mul_left (4 ^ r) h4ge
            nlinarith
          have h4 : 4 * 4 ^ r * (4 ^ (m - (i : ℕ)) * xm) = 4 * 4 ^ (k - 1) * xm := by
            rw [hpow_split]; ring
          have h5 : 16 * (4 ^ r * y) ≤ 15 * N := by
            have h7 : 16 * (4 ^ r * g i) ≤ 4 * 4 ^ (k - 1) * g i := by
              rw [hpow_split]
              nlinarith
            have h8 : 4 * (4 ^ r * (4 ^ (m - (i : ℕ)) * xm)) ≤ 3 * N := by
              nlinarith [h4, h2]
            have h9 : 16 * (4 ^ r * y) =
                16 * (4 ^ r * g i) + 4 * (4 * (4 ^ r * (4 ^ (m - (i : ℕ)) * xm))) := by
              simp only [y]; ring
            omega
          omega
        have hy1 : 1 ≤ y := by omega
        have hyN : y ≤ N := le_trans (Nat.le_mul_of_pos_left y (by positivity)) hyHi
        have hLy : chainLen N y = 2 * r + 1 := chainLen_eq_of_bounds hy1 hyLo hyHi
        by_contra hnotB
        apply hxmSumNotBad i
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hy1, hyN⟩, hyOdd⟩,
          ⟨r, hLy⟩, (i : ℕ), Finset.mem_range.mpr (by rw [hLy]; omega), by rw [hLy]; omega, ?_⟩
        have hpow : (2 : ℕ) ^ (2 * (i : ℕ)) = 4 ^ (i : ℕ) := by rw [pow_mul]; norm_num
        rwa [hpow]
      -- Extend g to Fin (m + 1) using Fin.snoc.
      refine ⟨Fin.snoc g xm, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa using hxmU
        · intro j; simpa using hgU j
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simpa using hxmB
        · intro j; simpa using hgB j
      · intro i j
        refine Fin.lastCases ?_ ?_ j
        · refine Fin.lastCases ?_ ?_ i
          · intro hij; exact (lt_irrefl _ hij).elim
          · intro i' _
            simpa using hxmSumB i'
        · intro j'
          refine Fin.lastCases ?_ ?_ i
          · intro hij
            simp only [Fin.val_last, Fin.val_castSucc] at hij
            omega
          · intro i' hij
            simpa using hgsum i' j' (by simpa using hij)
  obtain ⟨g, hgU, hgB, hgsum⟩ := hbuild k le_rfl
  -- Strict monotonicity of i ↦ 4^i * g i guarantees S has cardinality k.
  have hstrict : StrictMono (fun i : Fin k ↦ 4 ^ (i : ℕ) * g i) := by
    intro i j hij
    obtain ⟨_, _, _, hgiHi⟩ := hU_mem (g i) (hgU i)
    obtain ⟨_, _, hgjLo, _⟩ := hU_mem (g j) (hgU j)
    have hpow_le : 4 ^ ((i : ℕ) + 1) ≤ 4 ^ (j : ℕ) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h1 : 4 * 4 ^ (k - 1) * (4 ^ (i : ℕ) * g i) ≤ 3 * 4 ^ (i : ℕ) * N := by
      calc 4 * 4 ^ (k - 1) * (4 ^ (i : ℕ) * g i)
          = 4 ^ (i : ℕ) * (4 * 4 ^ (k - 1) * g i) := by ring
        _ ≤ 4 ^ (i : ℕ) * (3 * N) := Nat.mul_le_mul_left _ hgiHi
        _ = 3 * 4 ^ (i : ℕ) * N := by ring
    have h2 : 2 * 4 ^ (j : ℕ) * N < 4 * 4 ^ (k - 1) * (4 ^ (j : ℕ) * g j) := by
      calc 2 * 4 ^ (j : ℕ) * N
          = 2 * 4 ^ (j : ℕ) * N := rfl
        _ < 2 * 4 ^ (j : ℕ) * (2 * 4 ^ (k - 1) * g j) :=
            Nat.mul_lt_mul_of_pos_left hgjLo (by positivity)
        _ = 4 * 4 ^ (k - 1) * (4 ^ (j : ℕ) * g j) := by ring
    have h3 : 3 * 4 ^ (i : ℕ) * N ≤ 2 * 4 ^ (j : ℕ) * N := by
      have : 3 * 4 ^ (i : ℕ) ≤ 2 * 4 ^ (j : ℕ) := by
        have h4 : 4 * 4 ^ (i : ℕ) = 4 ^ ((i : ℕ) + 1) := by rw [pow_succ']
        omega
      exact Nat.mul_le_mul_right N this
    have h4 : 4 * 4 ^ (k - 1) * (4 ^ (i : ℕ) * g i) < 4 * 4 ^ (k - 1) * (4 ^ (j : ℕ) * g j) :=
      lt_of_le_of_lt (h1.trans h3) h2
    exact Nat.lt_of_mul_lt_mul_left h4
  set S := Finset.univ.image (fun i : Fin k ↦ 4 ^ (i : ℕ) * g i)
  refine ⟨S, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact hgB i
  · rw [Finset.card_image_of_injective _ hstrict.injective, Finset.card_univ, Fintype.card_fin]
  · intro x hx y hy hxy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    have hij : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hxy (by rw [Fin.ext h])
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hgsum i j hlt
    · rw [Nat.add_comm]
      exact hgsum j i hgt

/-- Lower bound on the cardinality of the odd candidate set `U`. -/
private lemma card_U_ge (k N : ℕ) :
    (N : ℝ) / (8 * (4 ^ (k - 1) : ℝ)) - 2 ≤ ((candU k N).card : ℝ) := by
  set U := candU k N
  set M := 4 ^ (k - 1)
  have hMpos : 1 ≤ M := Nat.one_le_pow _ _ (by norm_num)
  set lo := N / (2 * M) + 1
  set hi := (3 * N) / (4 * M)
  have hsub : ((Icc lo hi).filter Odd) ⊆ U := by
    intro x hx
    have ⟨hxIcc, hxodd⟩ := Finset.mem_filter.mp hx
    have ⟨hxlo, hxhi⟩ := Finset.mem_Icc.mp hxIcc
    have h1 : N < 2 * M * x := by
      have : N / (2 * M) + 1 ≤ x := hxlo
      have hdiv := Nat.lt_mul_div_succ N (show 0 < 2 * M by omega)
      calc N < 2 * M * (N / (2 * M) + 1) := hdiv
        _ ≤ 2 * M * x := Nat.mul_le_mul_left _ this
    have h2 : 4 * M * x ≤ 3 * N := by
      calc 4 * M * x ≤ 4 * M * ((3 * N) / (4 * M)) := Nat.mul_le_mul_left _ hxhi
        _ ≤ 3 * N := Nat.mul_div_le (3 * N) (4 * M)
    have hxN : x ≤ N := by
      have : 4 * M * x ≤ 3 * N := h2
      have : 4 * x ≤ 4 * M * x := by
        have := Nat.mul_le_mul_left 4 hMpos
        nlinarith
      omega
    have hx1 : 1 ≤ x := le_trans (Nat.succ_le_succ (Nat.zero_le _)) hxlo
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx1, hxN⟩, hxodd, h1, h2⟩
  -- Number of odd integers in Icc lo hi is at least (hi - lo) / 2.
  have hodd_ge : (hi - lo) / 2 ≤ ((Icc lo hi).filter Odd).card := by
    let φ : ℕ → ℕ := fun t ↦ if Odd (lo + 2 * t) then lo + 2 * t else lo + 2 * t + 1
    have hmaps : Set.MapsTo φ (range ((hi - lo) / 2)) (((Icc lo hi).filter Odd : Finset ℕ) : Set ℕ) := by
      intro t ht
      have ht' : t < (hi - lo) / 2 := Finset.mem_range.mp ht
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, φ]
      split_ifs with h
      · exact ⟨⟨by omega, by omega⟩, h⟩
      · refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [Nat.odd_iff] at h ⊢
        omega
    have hinj : Set.InjOn φ (range ((hi - lo) / 2)) := by
      intro t₁ _ t₂ _ heq
      simp only [φ] at heq
      by_cases h1 : Odd (lo + 2 * t₁) <;> by_cases h2 : Odd (lo + 2 * t₂) <;>
        simp only [h1, h2, ↓reduceIte] at heq
      · omega
      · rw [Nat.odd_iff] at h1 h2; omega
      · rw [Nat.odd_iff] at h1 h2; omega
      · omega
    have hcard := Finset.card_le_card_of_injOn φ hmaps hinj
    rwa [Finset.card_range] at hcard
  have hU_ge_nat : (hi - lo) / 2 ≤ U.card := hodd_ge.trans (Finset.card_le_card hsub)
  have hMreal : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hlo_le : (lo : ℝ) ≤ (N : ℝ) / (2 * M) + 1 := by
    have : ((N / (2 * M) : ℕ) : ℝ) ≤ (N : ℝ) / (2 * M) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self N (2 * M)
    push_cast [lo]
    linarith
  have hhi_ge : 3 * (N : ℝ) / (4 * M) - 1 < (hi : ℝ) := by
    have h1 : 3 * N < 4 * M * (hi + 1) := Nat.lt_mul_div_succ (3 * N) (by omega)
    have h2 : 3 * (N : ℝ) < 4 * (M : ℝ) * ((hi : ℝ) + 1) := by exact_mod_cast h1
    rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
    linarith
  have hdiv_ge : ((hi : ℝ) - (lo : ℝ)) / 2 - 1 ≤ (((hi - lo) / 2 : ℕ) : ℝ) := by
    by_cases hle : lo ≤ hi
    · have h1 : hi - lo ≤ 2 * ((hi - lo) / 2) + 1 := by omega
      have h2 : (hi : ℝ) - (lo : ℝ) ≤ 2 * (((hi - lo) / 2 : ℕ) : ℝ) + 1 := by
        have : ((hi - lo : ℕ) : ℝ) ≤ 2 * (((hi - lo) / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h1
        rwa [Nat.cast_sub hle] at this
      linarith
    · have : (hi : ℝ) ≤ (lo : ℝ) := by exact_mod_cast (by omega : hi ≤ lo)
      have : (0 : ℝ) ≤ (((hi - lo) / 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
  have hU_r : (((hi - lo) / 2 : ℕ) : ℝ) ≤ (U.card : ℝ) := by exact_mod_cast hU_ge_nat
  have hgoal : (N : ℝ) / (8 * (M : ℝ)) - 2 ≤ ((hi : ℝ) - (lo : ℝ)) / 2 - 1 := by
    have : (N : ℝ) / (8 * (M : ℝ)) = (3 * (N : ℝ) / (4 * M) - (N : ℝ) / (2 * M)) / 2 := by ring
    linarith
  simpa [M, U] using hgoal.trans (hdiv_ge.trans hU_r)

/-- `Nat.log 2 N` grows sublinearly: for any `c > 0`, eventually `(Nat.log 2 N : ℝ) ≤ c * N`. -/
private lemma nat_log_two_le_linear (c : ℝ) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, (Nat.log 2 N : ℝ) ≤ c * N := by
  have hlim : Tendsto (fun N : ℕ ↦ (Real.log (N : ℝ)) / (N : ℝ)) atTop (𝓝 0) := by
    have h1 := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    simp only [pow_one, one_mul, add_zero] at h1
    exact h1.comp tendsto_natCast_atTop_atTop
  have hev := (tendsto_order.mp hlim).2 (c * Real.log 2) (by positivity)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₁, hN₁⟩ := hev
  refine ⟨max N₁ 2, fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < N := by positivity
  have hlt := hN₁ N (le_trans (le_max_left _ _) hN)
  have hlog_le : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log (N : ℝ) := by
    have hpow : (2 : ℝ) ^ (Nat.log 2 N) ≤ (N : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h1 := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow] at h1
  have h2 : Real.log (N : ℝ) < c * Real.log 2 * N := (div_lt_iff₀ hNpos).mp hlt
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

end Proof

/--
Choi, Erdős, and Szemerédi [CES75] have proved that, for all $k\geq 3$, there exists $\epsilon_k>0$
such that (for large enough $N$) $f_k(N)\leq \left(\frac{2}{3}-\epsilon_k\right)N$.
-/
theorem erdos_865.variants.upper_bound (k : ℕ) (hk : 3 ≤ k) :
    ∃ ε > 0, ∀ᶠ N in atTop, (f N k : ℝ) ≤ (2 / 3 - ε) * N := by
  set ε : ℝ := 1 / (64 * (k : ℝ) * (4 ^ (k - 1) : ℝ))
  have hεpos : 0 < ε := by positivity
  refine ⟨ε, hεpos, ?_⟩
  obtain ⟨N₁, hthm7⟩ := ces_thm7_of_doubles k ε hεpos
  obtain ⟨N₂, hlog⟩ := nat_log_two_le_linear (1 / (32 * (k : ℝ) * (4 ^ (k - 1) : ℝ))) (by positivity)
  rw [Filter.eventually_atTop]
  set N₃ : ℕ := Nat.ceil (128 * (k : ℝ) * (4 ^ (k - 1) : ℝ)) + 1
  refine ⟨max (max N₁ N₂) (max N₃ 10), fun N hN ↦ ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN10 : 10 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  set m : ℕ := ⌊(2 / 3 - ε) * (N : ℝ)⌋₊
  have hm_le : (m : ℝ) ≤ (2 / 3 - ε) * N := by
    refine Nat.floor_le ?_
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have h4 : (1 : ℝ) ≤ (4 ^ (k - 1) : ℝ) := by exact_mod_cast Nat.one_le_pow (k - 1) 4 (by norm_num)
    have hεle : ε ≤ 1 / 64 := by
      simp only [ε]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  have hm_ge : (2 / 3 - ε) * N - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
  -- Show f N k ≤ m by proving m belongs to the defining set of f N k.
  suffices hmem : m ∈ {m' | ∀ A ⊆ Icc 1 N, A.card ≥ m' →
      ∃ S ⊆ A, S.card = k ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y ∈ A} by
    have hle : f N k ≤ m := Nat.sInf_le hmem
    exact le_trans (by exact_mod_cast hle) hm_le
  intro A hAN hAcard
  set D := A.filter fun a ↦ 2 * a ∈ A
  by_cases hD : ε * N ≤ (D.card : ℝ)
  · exact hthm7 N hN1 A hAN hD
  · push Not at hD
    set B := A \ D
    have hBA : B ⊆ A := Finset.sdiff_subset
    have hBN : B ⊆ Icc 1 N := hBA.trans hAN
    have hP : ∀ a ∈ B, 2 * a ∉ B := by
      intro a ha h2a
      have haA : a ∈ A := (Finset.mem_sdiff.mp ha).1
      have haNotD : a ∉ D := (Finset.mem_sdiff.mp ha).2
      have h2aA : 2 * a ∈ A := (Finset.mem_sdiff.mp h2a).1
      exact haNotD (Finset.mem_filter.mpr ⟨haA, h2aA⟩)
    have hBcard : (2 / 3 - 2 * ε) * N - 1 < (B.card : ℝ) := by
      have hDsub : D ⊆ A := Finset.filter_subset _ _
      have hB_eq : B.card + D.card = A.card := Finset.card_sdiff_add_card_eq_card hDsub
      have hB_r : (B.card : ℝ) + (D.card : ℝ) = (A.card : ℝ) := by exact_mod_cast hB_eq
      have hAm : (m : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hAcard
      linarith
    set Bad := badOdds N B
    set U := candU k N
    have hBad_bound : (B.card : ℝ) + (Bad.card : ℝ) ≤ (evenValCount N : ℝ) := by
      exact_mod_cast card_bad_odd_le N B hBN hP
    have hE_bound : 3 * (evenValCount N : ℝ) ≤ 2 * (N : ℝ) + (Nat.log 2 N : ℝ) + 1 := by
      exact_mod_cast three_mul_evenValCount_le N (by omega)
    have hlogN := hlog N hN2
    have hU_ge : (N : ℝ) / (8 * (4 ^ (k - 1) : ℝ)) - 2 ≤ (U.card : ℝ) := card_U_ge k N
    have hN3_r : 128 * (k : ℝ) * (4 ^ (k - 1) : ℝ) ≤ N :=
      le_trans (Nat.le_ceil _) (by exact_mod_cast (Nat.le_succ _).trans hN3)
    have hk_pos : (0 : ℝ) < k := by positivity
    have h4_pos : (0 : ℝ) < (4 ^ (k - 1) : ℝ) := by positivity
    have hBad_le : (Bad.card : ℝ) < 2 * ε * N + ((Nat.log 2 N : ℝ) + 1) / 3 + 1 := by
      linarith
    have hkBad_lt_U : ((k * Bad.card : ℕ) : ℝ) < (U.card : ℝ) := by
      push_cast
      have h1 : (k : ℝ) * (2 * ε * N) = (N : ℝ) / (32 * (4 ^ (k - 1) : ℝ)) := by
        simp only [ε]; field_simp; ring
      have h2 : (k : ℝ) * ((Nat.log 2 N : ℝ) / 3) ≤ (N : ℝ) / (96 * (4 ^ (k - 1) : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_left hlogN (by positivity : (0 : ℝ) ≤ (k : ℝ) / 3)
        have heq1 : (k : ℝ) / 3 * (Nat.log 2 N : ℝ) = (k : ℝ) * ((Nat.log 2 N : ℝ) / 3) := by ring
        have heq2 : (k : ℝ) / 3 * (1 / (32 * (k : ℝ) * (4 ^ (k - 1) : ℝ)) * N) =
            (N : ℝ) / (96 * (4 ^ (k - 1) : ℝ)) := by field_simp; ring
        linarith
      have h3 : (k : ℝ) * (4 / 3) + 2 ≤ (N : ℝ) / (32 * (4 ^ (k - 1) : ℝ)) := by
        have h4ge : (1 : ℝ) ≤ (4 ^ (k - 1) : ℝ) := by
          exact_mod_cast Nat.one_le_pow (k - 1) 4 (by norm_num)
        have h128 : 4 * (k : ℝ) ≤ (N : ℝ) / (32 * (4 ^ (k - 1) : ℝ)) := by
          rw [le_div_iff₀ (by positivity)]
          linarith
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
        linarith
      have h4 : (k : ℝ) * (Bad.card : ℝ) <
          (k : ℝ) * (2 * ε * N) + (k : ℝ) * ((Nat.log 2 N : ℝ) / 3) + (k : ℝ) * (4 / 3) := by
        have := mul_lt_mul_of_pos_left hBad_le hk_pos
        linarith
      have h5 : (N : ℝ) / (32 * (4 ^ (k - 1) : ℝ)) + (N : ℝ) / (96 * (4 ^ (k - 1) : ℝ)) +
          (N : ℝ) / (32 * (4 ^ (k - 1) : ℝ)) ≤ (N : ℝ) / (8 * (4 ^ (k - 1) : ℝ)) := by
        have : (N : ℝ) / (32 * (4 ^ (k - 1) : ℝ)) + (N : ℝ) / (96 * (4 ^ (k - 1) : ℝ)) +
            (N : ℝ) / (32 * (4 ^ (k - 1) : ℝ)) = 7 / 96 * ((N : ℝ) / (4 ^ (k - 1) : ℝ)) := by ring
        have : (N : ℝ) / (8 * (4 ^ (k - 1) : ℝ)) = 12 / 96 * ((N : ℝ) / (4 ^ (k - 1) : ℝ)) := by ring
        have hnonneg : 0 ≤ (N : ℝ) / (4 ^ (k - 1) : ℝ) := by positivity
        linarith
      linarith
    have hkBad_lt_nat : k * Bad.card < U.card := by exact_mod_cast hkBad_lt_U
    obtain ⟨S, hSB, hScard, hSsum⟩ := exists_k_clique_of_small_bad k N (by omega) B hkBad_lt_nat
    exact ⟨S, hSB.trans hBA, hScard, fun x hx y hy hxy ↦ hBA (hSsum x hx y hy hxy)⟩

end Erdos865
