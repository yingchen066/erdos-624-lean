/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Portions adapted from google-deepmind/formal-conjectures
(Copyright 2025-2026 The Formal Conjectures Authors).
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Lattice.Nat
public import Erdos624

/-!
# Verified Solution for `Challenge.lean` (Erdős Problem 624 Disproof)

Discharges `Erdos624Challenge.erdos_624` from `Erdos624.RepairAndMain` using exclusively
Lean 4's three foundational axioms `[propext, Classical.choice, Quot.sound]`.
-/

@[expose] public section

namespace Erdos624Challenge

open Filter Finset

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

/--
Disproof of Erdős Problem 624: it is NOT the case that $H(n) - \log_2 n \to \infty$ as
$n \to \infty$. Specifically, for all $k \ge 30$, $H(2^{8k}) \le 8k + 31$, so
$H(2^{8k}) - \log_2(2^{8k}) \le 31$ along an unbounded subsequence.
-/
theorem erdos_624 :
    ¬ Filter.atTop.Tendsto (fun n : ℕ => (H n : ℝ) - Real.logb 2 (n : ℝ)) Filter.atTop :=
  Erdos624.not_erdos_624

end Erdos624Challenge
