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

/-!
# Challenge Specification: Disproof of Erdős Problem 624

Self-contained Mathlib-only specification of the disproof of Erdős Problem 624,
matching `FormalConjectures/ErdosProblems/624.lean` from
`google-deepmind/formal-conjectures` verbatim.

*References:*
- [erdosproblems.com/624](https://www.erdosproblems.com/624)
- P. Erdős and A. Hajnal, *On a combinatorial problem*, Mat. Lapok 19 (1968), 345–348
- Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer (November 2026),
  disproof of Erdős Problem 624 ($H(2^{8k}) \le 8k + O(1)$)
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
    ¬ Filter.atTop.Tendsto (fun n : ℕ => (H n : ℝ) - Real.logb 2 (n : ℝ)) Filter.atTop := by
  sorry

end Erdos624Challenge
