/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Portions adapted from google-deepmind/formal-conjectures
(Copyright 2025-2026 The Formal Conjectures Authors).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Erdos624.LinearAlgebraCounting
public import Erdos624.EvenSubspace
public import Erdos624.RatioCovering
public import Erdos624.BaseColoring

/-!
# Step 3 Repair Coloring and Disproof of Erdős Problem 624

Starting from the base coloring `f₀` of `Erdos624.BaseColoring` (which leaves at most
`M = 81 * k ^ 2` uncovered colors on every subset `A₀` of size `m₀ = 8 * k + 26`), we choose
independent random repair colors on all `m₀`-subsets and apply Lemma A6 (pure-`ℕ` Bernoulli) to
cover every `(Y, c)` with `#Y = m = 8 * k + 31` for all `k ≥ 30`.

Transporting the resulting coloring across `Ground k ≃ Fin (2 ^ (8 * k))` yields:
* `existsEventuallySurjective_pow_two`: `ExistsEventuallySurjective (2 ^ (8 * k)) (8 * k + 31)`
  for all `k ≥ 30`.
* `H_pow_two_le`: `H (2 ^ (8 * k)) ≤ 8 * k + 31` for all `k ≥ 30`.
* `not_erdos_624`: `¬ Filter.atTop.Tendsto (fun n : ℕ => (H n : ℝ) - Real.logb 2 (n : ℝ)) Filter.atTop`,
  disproving Erdős Problem 624.
-/

@[expose] public section

namespace Erdos624

open Filter Finset

/-! ### Target Definitions (matching `FormalConjectures/ErdosProblems/624.lean` verbatim) -/

/--
The condition that an integer `m` ensures the existence of a function `f` covering `Fin n`
for all large enough subsets `Y`.
The property is invariant under bijection, so we use a representative `Fin n` for a finite set
of size `n`.
-/
def ExistsEventuallySurjective (n m : ℕ) : Prop :=
  ∃ (f : Finset (Fin n) → Fin n),
    ∀ (Y : Finset (Fin n)), #Y ≥ m →
      Y.powerset.image f = Finset.univ

/--
Let $H(n)$ be the minimum integer $m$ such that there is a function $f: \mathcal{P}(X) \to X$
where $X$ is a finite set of size $n$, such that for every subset $Y \subseteq X$ with $|Y| \ge m$,
the set $\{f(A) : A \subseteq Y\}$ covers $X$.
-/
noncomputable def H (n : ℕ) : ℕ :=
  if 0 < n then
    sInf {m : ℕ | ExistsEventuallySurjective n m}
  else 0

/-! ### Step 3: Repair Coloring on `Ground k` -/

section Repair

private theorem repair_binomial_bound {k : ℕ} (hk : 30 ≤ k) :
    repairBound k * (8 * k * (targetSize k + 1) + 1) ≤
      Nat.choose (targetSize k) repairSlack := by
  have h120 : 120 * Nat.choose (targetSize k) repairSlack =
      (targetSize k).descFactorial 5 := by
    have h := Nat.descFactorial_eq_factorial_mul_choose (targetSize k) 5
    have hf : (5 : ℕ).factorial = 120 := by decide
    simpa [repairSlack, hf] using h.symm
  have hdesc : (8 * k) ^ 5 ≤ (targetSize k).descFactorial 5 := by
    have hfac : (targetSize k).descFactorial 5 =
        targetSize k * (targetSize k - 1) * (targetSize k - 2) *
          (targetSize k - 3) * (targetSize k - 4) := by
      simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero]
      ring
    rw [hfac]
    have h0 : 8 * k ≤ targetSize k := by simp [targetSize]
    have h1 : 8 * k ≤ targetSize k - 1 := by simp [targetSize]
    have h2 : 8 * k ≤ targetSize k - 2 := by simp [targetSize]
    have h3 : 8 * k ≤ targetSize k - 3 := by simp [targetSize]
    have h4 : 8 * k ≤ targetSize k - 4 := by simp [targetSize]
    have hm1 := Nat.mul_le_mul h0 h1
    have hm2 := Nat.mul_le_mul hm1 h2
    have hm3 := Nat.mul_le_mul hm2 h3
    have hm4 := Nat.mul_le_mul hm3 h4
    calc (8 * k) ^ 5
        = 8 * k * (8 * k) * (8 * k) * (8 * k) * (8 * k) := by ring
      _ ≤ targetSize k * (targetSize k - 1) * (targetSize k - 2) *
            (targetSize k - 3) * (targetSize k - 4) := hm4
  have hpoly : 120 * (repairBound k * (8 * k * (targetSize k + 1) + 1)) ≤ (8 * k) ^ 5 := by
    simp only [repairBound, targetSize]
    have hE : 8 * k * (8 * k + 31 + 1) + 1 ≤ 74 * k ^ 2 := by nlinarith
    have hmul : 120 * (81 * k ^ 2 * (8 * k * (8 * k + 31 + 1) + 1)) ≤
        120 * (81 * k ^ 2 * (74 * k ^ 2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hE)
    have hpow : 120 * (81 * k ^ 2 * (74 * k ^ 2)) ≤ (8 * k) ^ 5 := by
      have hk4 : 0 ≤ k ^ 4 := Nat.zero_le _
      have h1 : 120 * (81 * k ^ 2 * (74 * k ^ 2)) = 719280 * k ^ 4 := by ring
      have h2 : (8 * k) ^ 5 = 32768 * k * k ^ 4 := by ring
      rw [h1, h2]
      exact Nat.mul_le_mul_right (k ^ 4) (by omega)
    exact hmul.trans hpow
  have h120_le : 120 * (repairBound k * (8 * k * (targetSize k + 1) + 1)) ≤
      120 * Nat.choose (targetSize k) repairSlack := by
    rw [h120]
    exact hpoly.trans hdesc
  exact Nat.le_of_mul_le_mul_left h120_le (by omega)

/-- Step 3: For every `k ≥ 30`, there exists a coloring `f : Finset (Ground k) → Ground k`
such that every `Y ⊆ Ground k` of size `≥ targetSize k = 8 * k + 31` satisfies
`Y.powerset.image f = Finset.univ`. -/
theorem exists_full_coloring_ground {k : ℕ} (hk : 30 ≤ k) :
    ∃ f : Finset (Ground k) → Ground k,
      ∀ (Y : Finset (Ground k)), #Y ≥ targetSize k →
        Y.powerset.image f = Finset.univ := by
  open scoped Classical in
  have hk1 : 1 ≤ k := by omega
  obtain ⟨f₀, hf₀⟩ := exists_base_coloring hk
  let BaseIdx := {A₀ : Finset (Ground k) // #A₀ = baseSize k}
  let Missing : BaseIdx → Finset (Ground k) := fun A =>
    Finset.univ \ (A.1.powerset.filter (fun S => #S < baseSize k)).image f₀
  let L : BaseIdx → Finset (Ground k) := fun A =>
    if (Missing A).Nonempty then Missing A else {(0, 0)}
  have hL_pos : ∀ A : BaseIdx, 1 ≤ #(L A) := by
    intro A
    dsimp only [L]
    split_ifs with hne
    · exact Finset.card_pos.mpr hne
    · simp
  have hL_le : ∀ A : BaseIdx, #(L A) ≤ repairBound k := by
    intro A
    dsimp only [L]
    split_ifs with hne
    · exact hf₀ A.1 A.2
    · simp only [Finset.card_singleton, repairBound]
      nlinarith
  have hMissing_sub : ∀ A : BaseIdx, Missing A ⊆ L A := by
    intro A c hc
    have hne : (Missing A).Nonempty := ⟨c, hc⟩
    simpa [L, hne] using hc
  let Ω_rep := ∀ A : BaseIdx, L A
  have : Nonempty Ω_rep := by
    refine ⟨fun A => ?_⟩
    have hne : (L A).Nonempty := Finset.card_pos.mp (hL_pos A)
    exact ⟨hne.choose, hne.choose_spec⟩
  let TargetIdx := {Y : Finset (Ground k) // #Y = targetSize k} × Ground k
  let Bad : TargetIdx → Ω_rep → Prop := fun ⟨Y, c⟩ ω =>
    c ∉ (Y.1.powerset.filter (fun S => #S < baseSize k)).image f₀ ∧
      ∀ A : BaseIdx, A.1 ⊆ Y.1 → (ω A).1 ≠ c
  set M := repairBound k
  set N := Nat.choose (targetSize k) repairSlack
  have hM2 : 2 ≤ M := by
    dsimp only [M, repairBound]
    nlinarith
  -- Per-(Y, c) repair failure bound
  have hbad : ∀ idx : TargetIdx,
      Nat.card {ω : Ω_rep // Bad idx ω} * M ^ N ≤ (M - 1) ^ N * Nat.card Ω_rep := by
    rintro ⟨Y, c⟩
    by_cases hcov : c ∈ (Y.1.powerset.filter (fun S => #S < baseSize k)).image f₀
    · have hempty : IsEmpty {ω : Ω_rep // Bad (Y, c) ω} :=
        ⟨fun ⟨_, h⟩ => h.1 hcov⟩
      have : Fintype {ω : Ω_rep // Bad (Y, c) ω} := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero, zero_mul]
      exact Nat.zero_le _
    · -- Every A₀ ⊆ Y of size baseSize k has c ∈ Missing A₀ ⊆ L A₀
      have hc_mem : ∀ A : BaseIdx, A.1 ⊆ Y.1 → c ∈ L A := by
        intro A hAY
        apply hMissing_sub A
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ c, fun hmem => hcov ?_⟩
        obtain ⟨S, hSmem, hSf⟩ := Finset.mem_image.mp hmem
        rw [Finset.mem_filter, Finset.mem_powerset] at hSmem
        exact Finset.mem_image.mpr
          ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hSmem.1.trans hAY), hSmem.2⟩, hSf⟩
      let P : ∀ A : BaseIdx, L A → Prop := fun A x => A.1 ⊆ Y.1 → x.1 ≠ c
      have hcard_bad : Nat.card {ω : Ω_rep // Bad (Y, c) ω} =
          ∏ A : BaseIdx, Nat.card {x : L A // P A x} := by
        have heq : Nat.card {ω : Ω_rep // Bad (Y, c) ω} =
            Nat.card {ω : Ω_rep // ∀ A : BaseIdx, P A (ω A)} := by
          refine Nat.card_congr
            { toFun := fun ⟨ω, h⟩ => ⟨ω, h.2⟩
              invFun := fun ⟨ω, h⟩ => ⟨ω, hcov, h⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl }
        rw [heq, card_pi_subtype]
      have hcard_rep : Nat.card Ω_rep = ∏ A : BaseIdx, #(L A) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_pi]
        simp_rw [Fintype.card_coe]
      let SubY : Finset BaseIdx := Finset.univ.filter (fun A : BaseIdx => A.1 ⊆ Y.1)
      have hSubY_card : #SubY = N := by
        have hbij : #SubY = #(Y.1.powersetCard (baseSize k)) := by
          refine Finset.card_bij (fun A _ => A.1) ?_ ?_ ?_
          · intro A hA
            have hAY : A.1 ⊆ Y.1 := (Finset.mem_filter.mp hA).2
            exact Finset.mem_powersetCard.mpr ⟨hAY, A.2⟩
          · intro A₁ _ A₂ _ heq
            exact Subtype.ext heq
          · intro S hS
            rw [Finset.mem_powersetCard] at hS
            exact ⟨⟨S, hS.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS.1⟩, rfl⟩
        rw [hbij, Finset.card_powersetCard, Y.2]
        have hsymm := Nat.choose_symm (show baseSize k ≤ targetSize k by
          simp [baseSize, targetSize])
        have hsub : targetSize k - baseSize k = repairSlack := by
          simp [baseSize, targetSize, repairSlack]
        rw [hsub] at hsymm
        exact hsymm.symm
      let wc : BaseIdx → ℕ := fun A => if A ∈ SubY then M else 1
      let wd : BaseIdx → ℕ := fun A => if A ∈ SubY then M - 1 else 1
      have hprod_wc : ∏ A : BaseIdx, wc A = M ^ N := by
        simp only [wc, Finset.prod_ite, Finset.prod_const, one_pow, mul_one,
          Finset.filter_mem_eq_inter, Finset.univ_inter, hSubY_card]
      have hprod_wd : ∏ A : BaseIdx, wd A = (M - 1) ^ N := by
        simp only [wd, Finset.prod_ite, Finset.prod_const, one_pow, mul_one,
          Finset.filter_mem_eq_inter, Finset.univ_inter, hSubY_card]
      have hcoord : ∀ A : BaseIdx,
          Nat.card {x : L A // P A x} * wc A ≤ wd A * #(L A) := by
        intro A
        by_cases hA : A ∈ SubY
        · have hAY : A.1 ⊆ Y.1 := (Finset.mem_filter.mp hA).2
          have hcLA : c ∈ L A := hc_mem A hAY
          have hcard_erase : Nat.card {x : L A // P A x} = #(L A) - 1 := by
            have heq : Nat.card {x : L A // P A x} = Nat.card ((L A).erase c) := by
              refine Nat.card_congr
                { toFun := fun ⟨⟨x, hx⟩, hne⟩ => ⟨x, Finset.mem_erase.mpr ⟨hne hAY, hx⟩⟩
                  invFun := fun ⟨x, hx⟩ => ⟨⟨x, Finset.mem_of_mem_erase hx⟩,
                    fun _ => (Finset.mem_erase.mp hx).1⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
            rw [heq, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_erase_of_mem hcLA]
          simp only [wc, wd, hA, ↓reduceIte, hcard_erase]
          have h1 := hL_pos A
          have h2 := hL_le A
          have hz : (((#(L A) - 1) * M : ℕ) : ℤ) ≤ (((M - 1) * #(L A) : ℕ) : ℤ) := by
            simp only [Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
            nlinarith [show (#(L A) : ℤ) ≤ (M : ℤ) from Nat.cast_le.mpr h2]
          exact_mod_cast hz
        · have hnotAY : ¬ A.1 ⊆ Y.1 := fun h => hA (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hcard_all : Nat.card {x : L A // P A x} = #(L A) := by
            have heq : Nat.card {x : L A // P A x} = Nat.card (L A) := by
              refine Nat.card_congr
                { toFun := fun ⟨x, _⟩ => x
                  invFun := fun x => ⟨x, fun h => absurd h hnotAY⟩
                  left_inv := fun _ => rfl
                  right_inv := fun _ => rfl }
            rw [heq, Nat.card_eq_fintype_card, Fintype.card_coe]
          simp only [wc, wd, hA, ↓reduceIte, mul_one, one_mul]
          exact hcard_all.le
      rw [hcard_bad, hcard_rep, ← hprod_wc, ← hprod_wd, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod (fun A _ => hcoord A)
  -- Index count and strict Bernoulli inequality
  set E := 8 * k * (targetSize k + 1)
  have hTarget_card : Fintype.card TargetIdx ≤ 2 ^ E := by
    have hYcard : Fintype.card {Y : Finset (Ground k) // #Y = targetSize k} =
        Nat.choose (2 ^ (8 * k)) (targetSize k) := by
      have heq : Fintype.card {Y : Finset (Ground k) // #Y = targetSize k} =
          #(Finset.powersetCard (targetSize k) (Finset.univ : Finset (Ground k))) := by
        rw [← Fintype.card_coe]
        refine Fintype.card_congr
          { toFun := fun ⟨Y, hY⟩ => ⟨Y, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hY⟩⟩
            invFun := fun ⟨Y, hY⟩ => ⟨Y, (Finset.mem_powersetCard.mp hY).2⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      rw [heq, Finset.card_powersetCard, Finset.card_univ, card_ground hk1]
    rw [Fintype.card_prod, hYcard, card_ground hk1]
    calc Nat.choose (2 ^ (8 * k)) (targetSize k) * 2 ^ (8 * k)
        ≤ (2 ^ (8 * k)) ^ (targetSize k) * 2 ^ (8 * k) :=
          Nat.mul_le_mul_right _ (choose_le_pow_self _ _)
      _ = 2 ^ (8 * k * targetSize k) * 2 ^ (8 * k) := by rw [← pow_mul]
      _ = 2 ^ E := by
          rw [← pow_add, show 8 * k * targetSize k + 8 * k = E by dsimp only [E]; ring]
  have hstrict : Fintype.card TargetIdx * (M - 1) ^ N < M ^ N := by
    calc Fintype.card TargetIdx * (M - 1) ^ N
        ≤ 2 ^ E * (M - 1) ^ N := Nat.mul_le_mul_right _ hTarget_card
      _ < M ^ N := pow_two_mul_pow_pred_lt_pow hM2 (repair_binomial_bound hk)
  obtain ⟨ω_rep, hω_rep⟩ := exists_not_bad_of_union_bound Bad hbad hstrict
  -- Assemble the full coloring f on Ground k
  let f : Finset (Ground k) → Ground k := fun S =>
    if #S < baseSize k then f₀ S
    else if heq : #S = baseSize k then (ω_rep ⟨S, heq⟩).1
    else (0, 0)
  refine ⟨f, fun Y hY => ?_⟩
  ext c
  simp only [Finset.mem_univ, iff_true, Finset.mem_image, Finset.mem_powerset]
  obtain ⟨Y', hY'sub, hY'card⟩ := Finset.exists_subset_card_eq hY
  by_cases hcov : c ∈ (Y'.powerset.filter (fun S => #S < baseSize k)).image f₀
  · obtain ⟨S, hSmem, hSf⟩ := Finset.mem_image.mp hcov
    rw [Finset.mem_filter, Finset.mem_powerset] at hSmem
    refine ⟨S, hSmem.1.trans hY'sub, ?_⟩
    simp [f, hSmem.2, hSf]
  · have hnotBad := hω_rep (⟨Y', hY'card⟩, c)
    simp only [Bad, not_and, not_forall, not_not] at hnotBad
    obtain ⟨⟨A₀, hA₀⟩, hAY', hAc⟩ := hnotBad hcov
    refine ⟨A₀, hAY'.trans hY'sub, ?_⟩
    simpa [f, hA₀] using hAc

end Repair

/-! ### Transport to `Fin (2 ^ (8 * k))` and Disproof of Erdős Problem 624 -/

/-- For every `k ≥ 30`, `ExistsEventuallySurjective (2 ^ (8 * k)) (8 * k + 31)`. -/
theorem existsEventuallySurjective_pow_two {k : ℕ} (hk : 30 ≤ k) :
    ExistsEventuallySurjective (2 ^ (8 * k)) (8 * k + 31) := by
  have hk1 : 1 ≤ k := by omega
  let e : Ground k ≃ Fin (2 ^ (8 * k)) := groundEquiv hk1
  obtain ⟨f, hf⟩ := exists_full_coloring_ground hk
  refine ⟨fun S => e (f (S.map e.symm.toEmbedding)), fun Y hY => ?_⟩
  let Y₀ : Finset (Ground k) := Y.map e.symm.toEmbedding
  have hY₀_card : #Y₀ ≥ targetSize k := by
    rw [Finset.card_map]
    exact hY
  have hcov : Y₀.powerset.image f = Finset.univ := hf Y₀ hY₀_card
  ext y
  simp only [Finset.mem_univ, iff_true, Finset.mem_image, Finset.mem_powerset]
  have hmem : e.symm y ∈ Y₀.powerset.image f := by
    rw [hcov]
    exact Finset.mem_univ _
  obtain ⟨S₀, hS₀mem, hS₀f⟩ := Finset.mem_image.mp hmem
  rw [Finset.mem_powerset] at hS₀mem
  let S : Finset (Fin (2 ^ (8 * k))) := S₀.map e.toEmbedding
  have hSsub : S ⊆ Y := by
    intro a ha
    obtain ⟨x, hxS₀, rfl⟩ := Finset.mem_map.mp ha
    have hxY₀ : x ∈ Y₀ := hS₀mem hxS₀
    obtain ⟨b, hbY, hbx⟩ := Finset.mem_map.mp hxY₀
    have : e x = b := by
      have : e.symm b = x := hbx
      rw [← this, Equiv.apply_symm_apply]
    simpa [this] using hbY
  have hSmap : S.map e.symm.toEmbedding = S₀ := by
    ext x
    simp only [S, Finset.mem_map, Equiv.coe_toEmbedding]
    constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, hzx⟩
      rw [Equiv.symm_apply_apply] at hzx
      exact hzx ▸ hz
    · intro hx
      exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  refine ⟨S, hSsub, ?_⟩
  rw [hSmap, hS₀f, Equiv.apply_symm_apply]

/-- Explicit upper bound `H (2 ^ (8 * k)) ≤ 8 * k + 31` for all `k ≥ 30`. -/
theorem H_pow_two_le {k : ℕ} (hk : 30 ≤ k) :
    H (2 ^ (8 * k)) ≤ 8 * k + 31 := by
  have hpos : 0 < 2 ^ (8 * k) := by positivity
  simp only [H, hpos, ↓reduceIte]
  exact Nat.sInf_le (existsEventuallySurjective_pow_two hk)

/-- Disproof of Erdős Problem 624: `H(n) - log₂ n` does NOT diverge to `+∞`, because along the
subsequence `n = 2 ^ (8 * k)` (`k ≥ 30`) we have `H(n) - log₂ n ≤ 31`. -/
theorem not_erdos_624 :
    ¬ Filter.atTop.Tendsto (fun n : ℕ => (H n : ℝ) - Real.logb 2 (n : ℝ)) Filter.atTop := by
  intro htend
  have hev := Filter.tendsto_atTop.mp htend 32
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  let k : ℕ := max 30 N
  have hk30 : 30 ≤ k := le_max_left 30 N
  have hkN : N ≤ k := le_max_right 30 N
  have hn_ge : N ≤ 2 ^ (8 * k) := by
    have hlt : 8 * k < 2 ^ (8 * k) := Nat.lt_two_pow_self
    omega
  have h32 : (32 : ℝ) ≤ (H (2 ^ (8 * k)) : ℝ) - Real.logb 2 ((2 ^ (8 * k) : ℕ) : ℝ) :=
    hN (2 ^ (8 * k)) hn_ge
  have hH_le : (H (2 ^ (8 * k)) : ℝ) ≤ ((8 * k + 31 : ℕ) : ℝ) :=
    Nat.cast_le.mpr (H_pow_two_le hk30)
  have hlog : Real.logb 2 ((2 ^ (8 * k) : ℕ) : ℝ) = ((8 * k : ℕ) : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
  rw [hlog] at h32
  push_cast at hH_le h32
  linarith

end Erdos624
