/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Pow
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Linear-Algebraic and Pure-`ℕ` Counting Lemmas over `ZMod 2`

This module establishes the six general counting lemmas used throughout the disproof of
Erdős Problem 624:

* `exists_not_mem_of_lt_of_lt` (Lemma A1): two proper submodules cannot cover an ambient submodule.
* `card_preimage_mul_eq` (Lemma A2): uniform fibers of surjective `AddMonoidHom`s between finite
  groups.
* `pow_sq_le_four_mul_prod_sub_pow` (Lemma A3): $2^{r^2} \le 4 \prod_{i=0}^{r-1} (2^r - 2^i)$.
* `card_submodules_finrank_eq_le` (Lemma A4): at most $4 \cdot 2^{r(N-r)}$ subspaces of dimension
  $r$ in an $N$-dimensional `ZMod 2`-space.
* `card_linearMap_finrank_range_le` (Lemma A5): rank-deficiency count for linear maps between
  finite `ZMod 2`-spaces.
* `pow_two_mul_pow_pred_lt_pow` (Lemma A6): pure-`ℕ` Bernoulli inequality
  $2^E (M - 1)^N < M^N$ for $M \ge 2$ and $N \ge M(E + 1)$.
-/

@[expose] public section

namespace Erdos624

open Finset

/-! ### Lemma A1: Two proper submodules cannot cover a submodule -/

/-- Two strictly smaller submodules `U₁, U₂ < S` cannot cover `S`. -/
theorem exists_not_mem_of_lt_of_lt {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {S U₁ U₂ : Submodule R M} (h₁ : U₁ < S) (h₂ : U₂ < S) :
    ∃ x ∈ S, x ∉ U₁ ∧ x ∉ U₂ := by
  have ⟨u, huS, hu₁⟩ : ∃ u ∈ S, u ∉ U₁ := by
    by_contra h
    push Not at h
    exact h₁.not_ge h
  by_cases hu₂ : u ∈ U₂
  · have ⟨v, hvS, hv₂⟩ : ∃ v ∈ S, v ∉ U₂ := by
      by_contra h
      push Not at h
      exact h₂.not_ge h
    by_cases hv₁ : v ∈ U₁
    · refine ⟨u + v, S.add_mem huS hvS, ?_, ?_⟩
      · intro huv
        have : u = (u + v) - v := (add_sub_cancel_right u v).symm
        rw [this] at hu₁
        exact hu₁ (U₁.sub_mem huv hv₁)
      · intro huv
        have : v = (u + v) - u := (add_sub_cancel_left u v).symm
        rw [this] at hv₂
        exact hv₂ (U₂.sub_mem huv hu₂)
    · exact ⟨v, hvS, hv₁, hv₂⟩
  · exact ⟨u, huS, hu₁, hu₂⟩

/-! ### Lemma A2: Uniform fibers of surjective group homomorphisms -/

/-- Every fiber of a surjective `AddMonoidHom` between finite groups has the same cardinality as
the kernel. -/
private theorem card_fiber_eq_card_ker {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (π : A →+ B) (hπ : Function.Surjective π) (b : B) :
    Nat.card {a : A // π a = b} = Nat.card π.ker := by
  obtain ⟨a₀, rfl⟩ := hπ b
  refine Nat.card_congr
    { toFun := fun ⟨a, ha⟩ => ⟨a - a₀, by simp [AddMonoidHom.mem_ker, ha]⟩
      invFun := fun ⟨k, hk⟩ => ⟨k + a₀, by
        rw [AddMonoidHom.mem_ker] at hk
        simp [hk]⟩
      left_inv := fun ⟨a, _⟩ => by ext; exact sub_add_cancel a a₀
      right_inv := fun ⟨k, _⟩ => by ext; exact add_sub_cancel_right k a₀ }

/-- Uniform-fiber counting identity for a surjective `AddMonoidHom` `π : A →+ B`:
`|{a | P (π a)}| · |B| = |A| · |{b | P b}|`. -/
theorem card_preimage_mul_eq {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Finite A] [Finite B] (π : A →+ B) (hπ : Function.Surjective π) (P : B → Prop) :
    Nat.card {a : A // P (π a)} * Nat.card B = Nat.card A * Nat.card {b : B // P b} := by
  open scoped Classical in
  have : Fintype A := Fintype.ofFinite A
  have : Fintype B := Fintype.ofFinite B
  have hfiber : ∀ b : B, Fintype.card {a : A // π a = b} = Fintype.card π.ker := fun b => by
    simpa [Nat.card_eq_fintype_card] using card_fiber_eq_card_ker π hπ b
  have hS : Nat.card {a : A // P (π a)} = Nat.card {b : B // P b} * Fintype.card π.ker := by
    let e : {a : A // P (π a)} ≃ Σ b : {b : B // P b}, {a : A // π a = b.1} :=
      { toFun := fun ⟨a, ha⟩ => ⟨⟨π a, ha⟩, ⟨a, rfl⟩⟩
        invFun := fun ⟨⟨_, hb⟩, ⟨a, ha⟩⟩ => ⟨a, ha.symm ▸ hb⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨⟨b, hb⟩, ⟨a, ha⟩⟩ => by
          dsimp at ha ⊢
          cases ha
          rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp [hfiber, Nat.card_eq_fintype_card]
  have hA : Nat.card A = Nat.card B * Fintype.card π.ker := by
    let e : A ≃ Σ b : B, {a : A // π a = b} :=
      { toFun := fun a => ⟨π a, ⟨a, rfl⟩⟩
        invFun := fun ⟨_, ⟨a, _⟩⟩ => a
        left_inv := fun _ => rfl
        right_inv := fun ⟨b, ⟨a, ha⟩⟩ => by
          dsimp at ha ⊢
          cases ha
          rfl }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp [hfiber, Nat.card_eq_fintype_card]
  rw [hS, hA]
  ring

/-- Pulling back a fractional upper bound along a surjective linear map. -/
theorem card_preimage_le_of_surjective {R A B : Type*} [Semiring R]
    [AddCommGroup A] [AddCommGroup B] [Module R A] [Module R B] [Finite A] [Finite B]
    (π : A →ₗ[R] B) (hπ : Function.Surjective π) (P : B → Prop) {c d : ℕ}
    (h : Nat.card {b : B // P b} * c ≤ d * Nat.card B) :
    Nat.card {a : A // P (π a)} * c ≤ d * Nat.card A := by
  have hBpos : 0 < Nat.card B := Nat.card_pos
  have heq : Nat.card {a : A // P (π a)} * Nat.card B =
      Nat.card A * Nat.card {b : B // P b} :=
    card_preimage_mul_eq π.toAddMonoidHom hπ P
  have hmul : Nat.card {a : A // P (π a)} * c * Nat.card B ≤ d * Nat.card A * Nat.card B := by
    calc Nat.card {a : A // P (π a)} * c * Nat.card B
        = Nat.card {a : A // P (π a)} * Nat.card B * c := by ring
      _ = Nat.card A * (Nat.card {b : B // P b} * c) := by rw [heq]; ring
      _ ≤ Nat.card A * (d * Nat.card B) := Nat.mul_le_mul_left _ h
      _ = d * Nat.card A * Nat.card B := by ring
  exact Nat.le_of_mul_le_mul_right hmul hBpos

/-! ### Lemma A3: Lower bound on `∏_{i < r} (2^r - 2^i)` -/

private theorem one_sub_sum_le_prod_one_sub {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a : ι → ℚ) (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ a x := h0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := h1 x (Finset.mem_insert_self x s)
    have hs0 : ∀ i ∈ s, 0 ≤ a i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, a i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hsum0 : 0 ≤ ∑ i ∈ s, a i := Finset.sum_nonneg hs0
    have hmul : (1 - a x) * (1 - ∑ i ∈ s, a i) ≤ (1 - a x) * ∏ i ∈ s, (1 - a i) :=
      mul_le_mul_of_nonneg_left (ih hs0 hs1) (sub_nonneg.mpr hx1)
    nlinarith [mul_nonneg hx0 hsum0]

private theorem sum_half_pow_Ico (r : ℕ) (hr : 2 ≤ r) :
    ∑ j ∈ Finset.Ico 3 (r + 1), ((1 / 2 : ℚ) ^ j) = 1 / 4 - (1 / 2 : ℚ) ^ r := by
  induction r with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hr with heq | hlt
    · have hm1 : m = 1 := by omega
      subst hm1
      norm_num
    · have hm : 2 ≤ m := by omega
      have hIco : Finset.Ico 3 (m + 1 + 1) = insert (m + 1) (Finset.Ico 3 (m + 1)) := by
        ext j
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hIco, Finset.sum_insert (by simp), ih hm]
      ring

private theorem quarter_le_prod_one_sub_half_pow (r : ℕ) :
    (1 / 4 : ℚ) ≤ ∏ j ∈ Finset.Ico 1 (r + 1), (1 - (1 / 2 : ℚ) ^ j) := by
  match r with
  | 0 => norm_num
  | 1 =>
    have : Finset.Ico 1 2 = {1} := by decide
    rw [this]; norm_num
  | 2 =>
    have : Finset.Ico 1 3 = {1, 2} := by decide
    rw [this]; norm_num
  | r + 3 =>
    have hsplit : Finset.Ico 1 (r + 4) =
        insert 1 (insert 2 (Finset.Ico 3 (r + 4))) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hsplit, Finset.prod_insert (by simp), Finset.prod_insert (by simp)]
    have htail : (3 / 4 : ℚ) ≤ ∏ j ∈ Finset.Ico 3 (r + 4), (1 - (1 / 2 : ℚ) ^ j) := by
      have h1 := one_sub_sum_le_prod_one_sub (Finset.Ico 3 (r + 4)) (fun j => (1 / 2 : ℚ) ^ j)
        (fun j _ => by positivity)
        (fun j _ => pow_le_one₀ (by norm_num) (by norm_num))
      rw [sum_half_pow_Ico (r + 3) (by omega)] at h1
      have hpos : (0 : ℚ) ≤ (1 / 2 : ℚ) ^ (r + 3) := by positivity
      linarith
    nlinarith

/-- Lower bound on the count of ordered bases of `(ZMod 2)^r`:
`2^(r^2) ≤ 4 * ∏ i : Fin r, (2^r - 2^i)`. -/
theorem pow_sq_le_four_mul_prod_sub_pow (r : ℕ) :
    2 ^ (r ^ 2) ≤ 4 * ∏ i : Fin r, (2 ^ r - 2 ^ i.val) := by
  have hcast : ((2 ^ (r ^ 2) : ℕ) : ℚ) ≤
      ((4 * ∏ i : Fin r, (2 ^ r - 2 ^ i.val) : ℕ) : ℚ) := by
    have hprod_eq : ((∏ i : Fin r, (2 ^ r - 2 ^ i.val) : ℕ) : ℚ) =
        (2 : ℚ) ^ (r ^ 2) * ∏ j ∈ Finset.Ico 1 (r + 1), (1 - (1 / 2 : ℚ) ^ j) := by
      rw [Fin.prod_univ_eq_prod_range (fun i => 2 ^ r - 2 ^ i), Nat.cast_prod]
      have hterm : ∀ i ∈ Finset.range r,
          ((2 ^ r - 2 ^ i : ℕ) : ℚ) = (2 : ℚ) ^ r * (1 - (1 / 2 : ℚ) ^ (r - i)) := by
        intro i hi
        have hir : i < r := Finset.mem_range.mp hi
        have hle : 2 ^ i ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hir.le
        rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
        have h2r : (2 : ℚ) ^ r = (2 : ℚ) ^ i * (2 : ℚ) ^ (r - i) := by
          rw [← pow_add, Nat.add_sub_of_le hir.le]
        have hpow : (2 : ℚ) ^ r * (1 / 2 : ℚ) ^ (r - i) = (2 : ℚ) ^ i := by
          rw [h2r, mul_assoc, ← mul_pow]
          norm_num
        linarith
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.card_range, ← pow_mul, ← sq]
      congr 1
      refine Finset.prod_bij (fun i _ => r - i) ?_ ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_range] at hi
        simp only [Finset.mem_Ico]
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_range] at hi₁ hi₂
        omega
      · intro j hj
        simp only [Finset.mem_Ico] at hj
        refine ⟨r - j, ?_, by omega⟩
        simp only [Finset.mem_range]
        omega
      · intro _ _; rfl
    rw [Nat.cast_mul, Nat.cast_ofNat, hprod_eq, Nat.cast_pow, Nat.cast_ofNat]
    have hq := quarter_le_prod_one_sub_half_pow r
    have hpow_pos : (0 : ℚ) ≤ (2 : ℚ) ^ (r ^ 2) := by positivity
    nlinarith
  exact_mod_cast hcast

/-! ### Lemma A4: Counting `r`-dimensional subspaces over `ZMod 2` -/

private theorem sigma_ext_sub {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] {r : ℕ}
    {U₁ U₂ : {U : Submodule (ZMod 2) V // Module.finrank (ZMod 2) U = r}}
    {s₁ : {s : Fin r → U₁.1 // LinearIndependent (ZMod 2) s}}
    {s₂ : {s : Fin r → U₂.1 // LinearIndependent (ZMod 2) s}}
    (hU : U₁.1 = U₂.1) (hs : ∀ i, (s₁.1 i : V) = (s₂.1 i : V)) :
    (⟨U₁, s₁⟩ : Σ U : {U : Submodule (ZMod 2) V // Module.finrank (ZMod 2) U = r},
      {s : Fin r → U.1 // LinearIndependent (ZMod 2) s}) = ⟨U₂, s₂⟩ := by
  rcases U₁ with ⟨U₁, hU₁⟩
  rcases U₂ with ⟨U₂, hU₂⟩
  dsimp at hU
  subst hU
  congr 1
  ext i
  exact hs i

/-- The number of `r`-dimensional `ZMod 2`-submodules of an `N`-dimensional space `V` is at most
`4 * 2^(r * (N - r))`. -/
theorem card_submodules_finrank_eq_le {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] {r : ℕ} (hr : r ≤ Module.finrank (ZMod 2) V) :
    Nat.card {U : Submodule (ZMod 2) V // Module.finrank (ZMod 2) U = r} ≤
      4 * 2 ^ (r * (Module.finrank (ZMod 2) V - r)) := by
  open scoped Classical in
  have : Fintype V := Fintype.ofFinite V
  let N := Module.finrank (ZMod 2) V
  let SubR := {U : Submodule (ZMod 2) V // Module.finrank (ZMod 2) U = r}
  have : Finite SubR := Finite.of_injective (fun U : SubR => (U.1 : Set V))
    (fun U₁ U₂ h => Subtype.ext (SetLike.coe_injective h))
  have : Fintype SubR := Fintype.ofFinite SubR
  -- Bijection between linearly independent r-tuples in V and pairs (U, ordered basis of U)
  let e : {s : Fin r → V // LinearIndependent (ZMod 2) s} ≃
      Σ U : SubR, {s : Fin r → U.1 // LinearIndependent (ZMod 2) s} :=
    { toFun := fun ⟨s, hs⟩ =>
        let U : Submodule (ZMod 2) V := Submodule.span (ZMod 2) (Set.range s)
        have hU : Module.finrank (ZMod 2) U = r := by
          rw [finrank_span_eq_card hs, Fintype.card_fin]
        let s' : Fin r → U := fun i => ⟨s i, Submodule.subset_span ⟨i, rfl⟩⟩
        have hs' : LinearIndependent (ZMod 2) s' :=
          hs.of_comp U.subtype
        ⟨⟨U, hU⟩, ⟨s', hs'⟩⟩
      invFun := fun ⟨⟨U, _⟩, ⟨s', hs'⟩⟩ =>
        ⟨fun i => (s' i).1, hs'.map' U.subtype U.ker_subtype⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨U, hU⟩, ⟨s', hs'⟩⟩ => by
        have hspan : Submodule.span (ZMod 2) (Set.range (fun i => (s' i).1)) = U := by
          apply Submodule.eq_of_le_of_finrank_eq
          · rw [Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            exact (s' i).2
          · have hli : LinearIndependent (ZMod 2) (fun i => (s' i).1) :=
              hs'.map' U.subtype U.ker_subtype
            rw [finrank_span_eq_card hli, Fintype.card_fin, hU]
        exact sigma_ext_sub hspan (fun _ => rfl) }
  have hLHS : Nat.card {s : Fin r → V // LinearIndependent (ZMod 2) s} =
      ∏ i : Fin r, (2 ^ N - 2 ^ i.val) := by
    simpa [N, ZMod.card] using card_linearIndependent (K := ZMod 2) (V := V) hr
  have hRHS : Nat.card (Σ U : SubR, {s : Fin r → U.1 // LinearIndependent (ZMod 2) s}) =
      Nat.card SubR * ∏ i : Fin r, (2 ^ r - 2 ^ i.val) := by
    have hfiber : ∀ U : SubR,
        Nat.card {s : Fin r → U.1 // LinearIndependent (ZMod 2) s} =
          ∏ i : Fin r, (2 ^ r - 2 ^ i.val) := fun U => by
      have hle : r ≤ Module.finrank (ZMod 2) U.1 := le_of_eq U.2.symm
      simpa [U.2, ZMod.card] using card_linearIndependent (K := ZMod 2) (V := U.1) hle
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card]
    simp_rw [← Nat.card_eq_fintype_card, hfiber]
    simp
  have hcount : Nat.card SubR * ∏ i : Fin r, (2 ^ r - 2 ^ i.val) =
      ∏ i : Fin r, (2 ^ N - 2 ^ i.val) := by
    rw [← hRHS, ← Nat.card_congr e, hLHS]
  have hprod_le : ∏ i : Fin r, (2 ^ N - 2 ^ i.val) ≤ 2 ^ (r * N) := by
    calc ∏ i : Fin r, (2 ^ N - 2 ^ i.val)
        ≤ ∏ _i : Fin r, 2 ^ N :=
          Finset.prod_le_prod (fun _ _ => Nat.sub_le _ _)
      _ = (2 ^ N) ^ r := by simp
      _ = 2 ^ (r * N) := by rw [← pow_mul, mul_comm]
  have hmul : Nat.card SubR * 2 ^ (r ^ 2) ≤ (4 * 2 ^ (r * (N - r))) * 2 ^ (r ^ 2) := by
    calc Nat.card SubR * 2 ^ (r ^ 2)
        ≤ Nat.card SubR * (4 * ∏ i : Fin r, (2 ^ r - 2 ^ i.val)) :=
          Nat.mul_le_mul_left _ (pow_sq_le_four_mul_prod_sub_pow r)
      _ = 4 * (Nat.card SubR * ∏ i : Fin r, (2 ^ r - 2 ^ i.val)) := by ring
      _ = 4 * ∏ i : Fin r, (2 ^ N - 2 ^ i.val) := by rw [hcount]
      _ ≤ 4 * 2 ^ (r * N) := Nat.mul_le_mul_left 4 hprod_le
      _ = (4 * 2 ^ (r * (N - r))) * 2 ^ (r ^ 2) := by
          rw [mul_assoc, ← pow_add]
          congr 2
          have : r * (N - r) + r ^ 2 = r * N := by
            rw [sq, ← Nat.mul_add, Nat.sub_add_cancel hr]
          exact this.symm
  exact Nat.le_of_mul_le_mul_right hmul (by positivity)

/-! ### Lemma A5: Counting rank-deficient linear maps over `ZMod 2` -/

/-- Any submodule `S` of a finite-dimensional `ZMod 2`-space `V` with `finrank S ≤ r ≤ finrank V`
extends to a submodule `U ≥ S` of exact dimension `r`. -/
theorem exists_submodule_ge_finrank_eq {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Finite V] (S : Submodule (ZMod 2) V) {r : ℕ}
    (hSr : Module.finrank (ZMod 2) S ≤ r) (hr : r ≤ Module.finrank (ZMod 2) V) :
    ∃ U : Submodule (ZMod 2) V, S ≤ U ∧ Module.finrank (ZMod 2) U = r := by
  suffices ∀ d (S : Submodule (ZMod 2) V), Module.finrank (ZMod 2) S + d = r →
      ∃ U : Submodule (ZMod 2) V, S ≤ U ∧ Module.finrank (ZMod 2) U = r from
    this (r - Module.finrank (ZMod 2) S) S (Nat.add_sub_of_le hSr)
  intro d
  induction d with
  | zero =>
    intro S hS
    exact ⟨S, le_rfl, by omega⟩
  | succ d ih =>
    intro S hS
    have hlt : Module.finrank (ZMod 2) S < Module.finrank (ZMod 2) V := by omega
    have hne : S ≠ ⊤ := by
      intro htop
      rw [htop, finrank_top] at hlt
      exact lt_irrefl _ hlt
    have ⟨v, hv⟩ : ∃ v : V, v ∉ S := by
      by_contra h
      push Not at h
      exact hne (eq_top_iff.mpr fun v _ => h v)
    have hv0 : v ≠ 0 := fun h0 => hv (h0 ▸ S.zero_mem)
    let L := Submodule.span (ZMod 2) ({v} : Set V)
    have hL : Module.finrank (ZMod 2) L = 1 := finrank_span_singleton hv0
    have hinf : S ⊓ L = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rcases Submodule.mem_span_singleton.mp hx.2 with ⟨c, rfl⟩
      by_cases hc : c = 0
      · simp [hc]
      · exfalso
        have hc1 : c = 1 := by
          fin_cases c
          · exact absurd rfl hc
          · rfl
        rw [hc1, one_smul] at hx
        exact hv hx.1
    have hdim : Module.finrank (ZMod 2) (S ⊔ L : Submodule (ZMod 2) V) =
        Module.finrank (ZMod 2) S + 1 := by
      have h := Submodule.finrank_sup_add_finrank_inf_eq S L
      rw [hinf, finrank_bot, hL, add_zero] at h
      exact h
    obtain ⟨U, hSU, hUr⟩ := ih (S ⊔ L) (by omega)
    exact ⟨U, le_trans le_sup_left hSU, hUr⟩

/-- Finite-ness of the space of linear maps between finite modules. -/
theorem finite_linearMap {R W V : Type*} [Semiring R] [AddCommMonoid W] [Module R W]
    [AddCommMonoid V] [Module R V] [Finite W] [Finite V] : Finite (W →ₗ[R] V) :=
  Finite.of_injective DFunLike.coe DFunLike.coe_injective

/-- Cardinality of the space of `ZMod 2`-linear maps `W →ₗ[ZMod 2] V`. -/
theorem card_linearMap_zmod2 (W V : Type*)
    [AddCommGroup W] [Module (ZMod 2) W] [Finite W]
    [AddCommGroup V] [Module (ZMod 2) V] [Finite V] :
    Nat.card (W →ₗ[ZMod 2] V) = 2 ^ (Module.finrank (ZMod 2) W * Module.finrank (ZMod 2) V) := by
  have : Finite (W →ₗ[ZMod 2] V) := finite_linearMap
  have : Fintype (W →ₗ[ZMod 2] V) := Fintype.ofFinite (W →ₗ[ZMod 2] V)
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card,
    Module.finrank_linearMap]

/-- Fraction of `ZMod 2`-linear maps `W →ₗ[ZMod 2] V` of rank `≤ r` (for `r ≤ dim V`):
`|{φ | rank φ ≤ r}| · 2^((N - r)(D - r)) ≤ 4 · |W →ₗ V|`. -/
theorem card_linearMap_finrank_range_le {W V : Type*}
    [AddCommGroup W] [Module (ZMod 2) W] [Finite W]
    [AddCommGroup V] [Module (ZMod 2) V] [Finite V]
    {r : ℕ} (hr : r ≤ Module.finrank (ZMod 2) V) :
    Nat.card {φ : W →ₗ[ZMod 2] V // Module.finrank (ZMod 2) (LinearMap.range φ) ≤ r} *
      2 ^ ((Module.finrank (ZMod 2) V - r) * (Module.finrank (ZMod 2) W - r)) ≤
      4 * Nat.card (W →ₗ[ZMod 2] V) := by
  open scoped Classical in
  have : Finite (W →ₗ[ZMod 2] V) := finite_linearMap
  set D := Module.finrank (ZMod 2) W
  set N := Module.finrank (ZMod 2) V
  by_cases hDr : D < r
  · have hsub : D - r = 0 := Nat.sub_eq_zero_of_le hDr.le
    rw [hsub, mul_zero, pow_zero, mul_one]
    have hle : Nat.card {φ : W →ₗ[ZMod 2] V // Module.finrank (ZMod 2) (LinearMap.range φ) ≤ r} ≤
        Nat.card (W →ₗ[ZMod 2] V) :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    omega
  · push Not at hDr
    let SubR := {U : Submodule (ZMod 2) V // Module.finrank (ZMod 2) U = r}
    have : Finite SubR := Finite.of_injective (fun U : SubR => (U.1 : Set V))
      (fun U₁ U₂ h => Subtype.ext (SetLike.coe_injective h))
    have : Fintype SubR := Fintype.ofFinite SubR
    have : ∀ U : SubR, Finite (W →ₗ[ZMod 2] U.1) := fun _ => finite_linearMap
    have : ∀ U : SubR, Fintype (W →ₗ[ZMod 2] U.1) := fun _ => Fintype.ofFinite _
    -- Surjection from Σ U, (W →ₗ U) onto {φ | rank φ ≤ r}
    let f : (Σ U : SubR, (W →ₗ[ZMod 2] U.1)) →
        {φ : W →ₗ[ZMod 2] V // Module.finrank (ZMod 2) (LinearMap.range φ) ≤ r} :=
      fun ⟨⟨U, hU⟩, ψ⟩ =>
        ⟨U.subtype.comp ψ, by
          calc Module.finrank (ZMod 2) (LinearMap.range (U.subtype.comp ψ))
              ≤ Module.finrank (ZMod 2) U := by
                apply Submodule.finrank_mono
                rintro _ ⟨w, rfl⟩
                exact (ψ w).2
            _ = r := hU⟩
    have hf : Function.Surjective f := by
      rintro ⟨φ, hφ⟩
      obtain ⟨U, hrange, hU⟩ := exists_submodule_ge_finrank_eq (LinearMap.range φ) hφ hr
      refine ⟨⟨⟨U, hU⟩, φ.codRestrict U (fun w => hrange ⟨w, rfl⟩)⟩, ?_⟩
      ext w
      rfl
    have hcard_le : Nat.card {φ : W →ₗ[ZMod 2] V // Module.finrank (ZMod 2) (LinearMap.range φ) ≤ r} ≤
        Nat.card (Σ U : SubR, (W →ₗ[ZMod 2] U.1)) :=
      Nat.card_le_card_of_surjective f hf
    have hsigma : Nat.card (Σ U : SubR, (W →ₗ[ZMod 2] U.1)) = Nat.card SubR * 2 ^ (D * r) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_sigma, Nat.card_eq_fintype_card]
      have hterm : ∀ U : SubR, Fintype.card (W →ₗ[ZMod 2] U.1) = 2 ^ (D * r) := fun U => by
        rw [← Nat.card_eq_fintype_card, card_linearMap_zmod2, U.2]
      simp [hterm]
    have hSubR : Nat.card SubR ≤ 4 * 2 ^ (r * (N - r)) :=
      card_submodules_finrank_eq_le hr
    have hexp : r * (N - r) + D * r + (N - r) * (D - r) = D * N := by
      have h1 : (r : ℤ) ≤ (N : ℤ) := Nat.cast_le.mpr hr
      have h2 : (r : ℤ) ≤ (D : ℤ) := Nat.cast_le.mpr hDr
      have hz : ((r * (N - r) + D * r + (N - r) * (D - r) : ℕ) : ℤ) = ((D * N : ℕ) : ℤ) := by
        simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hr, Nat.cast_sub hDr]
        ring
      exact_mod_cast hz
    calc Nat.card {φ : W →ₗ[ZMod 2] V // Module.finrank (ZMod 2) (LinearMap.range φ) ≤ r} *
            2 ^ ((N - r) * (D - r))
        ≤ (Nat.card SubR * 2 ^ (D * r)) * 2 ^ ((N - r) * (D - r)) := by
          rw [← hsigma]
          exact Nat.mul_le_mul_right _ hcard_le
      _ ≤ (4 * 2 ^ (r * (N - r)) * 2 ^ (D * r)) * 2 ^ ((N - r) * (D - r)) := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hSubR)
      _ = 4 * 2 ^ (r * (N - r) + D * r + (N - r) * (D - r)) := by
          rw [mul_assoc, mul_assoc, ← pow_add, ← pow_add, add_assoc]
      _ = 4 * 2 ^ (D * N) := by rw [hexp]
      _ = 4 * Nat.card (W →ₗ[ZMod 2] V) := by rw [card_linearMap_zmod2]

/-! ### Lemma A6: Pure-`ℕ` Bernoulli inequality -/

/-- For `M ≥ 2` and `N ≥ M * (E + 1)`, we have `2 ^ E * (M - 1) ^ N < M ^ N`. -/
theorem pow_two_mul_pow_pred_lt_pow {M E N : ℕ} (hM : 2 ≤ M) (hN : M * (E + 1) ≤ N) :
    2 ^ E * (M - 1) ^ N < M ^ N := by
  have hM1_pos : (0 : ℚ) < ((M - 1 : ℕ) : ℚ) := by
    have : 0 < M - 1 := by omega
    exact_mod_cast this
  have hM_pos : (0 : ℚ) < (M : ℚ) := by
    have : 0 < M := by omega
    exact_mod_cast this
  have hM_sub : ((M - 1 : ℕ) : ℚ) = (M : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
  set q : ℚ := (M : ℚ) / ((M - 1 : ℕ) : ℚ)
  have hinv_nonneg : (0 : ℚ) ≤ 1 / (M : ℚ) := by positivity
  have hq_ge : 1 + 1 / (M : ℚ) ≤ q := by
    have h1 : 1 / (M : ℚ) ≤ 1 / ((M - 1 : ℕ) : ℚ) :=
      div_le_div_of_nonneg_left (by norm_num) hM1_pos (by linarith [hM_sub])
    have hq_eq : q = 1 + 1 / ((M - 1 : ℕ) : ℚ) := by
      dsimp only [q]
      field_simp
      linarith [hM_sub]
    linarith
  have hq_ge_one : 1 ≤ q := by linarith
  have hpowM : (2 : ℚ) ≤ q ^ M := by
    have hbern : (1 : ℚ) + (M : ℚ) * (1 / (M : ℚ)) ≤ (1 + 1 / (M : ℚ)) ^ M :=
      one_add_mul_le_pow (by linarith : (-2 : ℚ) ≤ 1 / (M : ℚ)) M
    have hM_mul : (M : ℚ) * (1 / (M : ℚ)) = 1 := by field_simp
    have hpow_mono : (1 + 1 / (M : ℚ)) ^ M ≤ q ^ M :=
      pow_le_pow_left₀ (by linarith) hq_ge M
    linarith
  have hlt_q : (2 : ℚ) ^ E < q ^ N := by
    calc (2 : ℚ) ^ E
        < (2 : ℚ) ^ (E + 1) := by
          rw [pow_succ]
          have : (0 : ℚ) < (2 : ℚ) ^ E := by positivity
          linarith
      _ ≤ (q ^ M) ^ (E + 1) := pow_le_pow_left₀ (by norm_num) hpowM (E + 1)
      _ = q ^ (M * (E + 1)) := (pow_mul q M (E + 1)).symm
      _ ≤ q ^ N := pow_le_pow_right₀ hq_ge_one hN
  have hlt_rat : ((2 ^ E * (M - 1) ^ N : ℕ) : ℚ) < ((M ^ N : ℕ) : ℚ) := by
    have hden_pos : (0 : ℚ) < ((M - 1 : ℕ) : ℚ) ^ N := pow_pos hM1_pos N
    have hmul : (2 : ℚ) ^ E * ((M - 1 : ℕ) : ℚ) ^ N < q ^ N * ((M - 1 : ℕ) : ℚ) ^ N :=
      mul_lt_mul_of_pos_right hlt_q hden_pos
    have hqN : q ^ N * ((M - 1 : ℕ) : ℚ) ^ N = (M : ℚ) ^ N := by
      dsimp only [q]
      rw [div_pow, div_mul_cancel₀ _ hden_pos.ne']
    rw [hqN] at hmul
    simpa [Nat.cast_mul, Nat.cast_pow] using hmul
  exact_mod_cast hlt_rat

end Erdos624
