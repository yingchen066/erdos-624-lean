# Formalized Disproof of Erdős Problem 624 in Lean 4

Machine-checked Lean 4 (`v4.36.0` + Mathlib4 `fc4f59e5`) formalization of a negative answer to **Erdős Problem 624**, matching `FormalConjectures/ErdosProblems/624.lean` verbatim with `0 sorry` in proof modules, `0` custom axioms, and `0 native_decide`.

## Target Statement

In `Challenge.lean` (Mathlib-only imports), `ExistsEventuallySurjective` and `H` are copied verbatim from `FormalConjectures/ErdosProblems/624.lean` in [`google-deepmind/formal-conjectures`](https://github.com/google-deepmind/formal-conjectures):

```lean
def ExistsEventuallySurjective (n m : ℕ) : Prop :=
  ∃ (f : Finset (Fin n) → Fin n),
    ∀ (Y : Finset (Fin n)), #Y ≥ m →
      Y.powerset.image f = Finset.univ

noncomputable def H (n : ℕ) : ℕ :=
  if 0 < n then
    sInf {m : ℕ | ExistsEventuallySurjective n m}
  else 0

theorem erdos_624 :
    ¬ Filter.atTop.Tendsto (fun n : ℕ => (H n : ℝ) - Real.logb 2 (n : ℝ)) Filter.atTop
```

## Proof Overview (`Erdos624/`)

We prove that for every $k \ge 30$, $H(2^{8k}) \le 8k + 31$, so $H(2^{8k}) - \log_2(2^{8k}) \le 31$ along an unbounded subsequence, refuting $H(n) - \log_2 n \to \infty$. The formalization is structured into five modular files using purely finite-dimensional `ZMod 2` linear algebra and pure-`ℕ` counting (with no measure theory):

1. **[`Erdos624/LinearAlgebraCounting.lean`](Erdos624/LinearAlgebraCounting.lean)**: Six general counting lemmas: two proper submodules cannot cover an ambient submodule (`exists_not_mem_of_lt_of_lt`); uniform fibers of surjective `AddMonoidHom`s (`card_preimage_mul_eq`); $2^{r^2} \le 4 \prod_{i=0}^{r-1}(2^r - 2^i)$ (`pow_sq_le_four_mul_prod_sub_pow`); subspace count $\le 4 \cdot 2^{r(N-r)}$ (`card_submodules_finrank_eq_le`); rank-deficiency bound for `ZMod 2`-linear maps (`card_linearMap_finrank_range_le`); and pure-`ℕ` Bernoulli inequality $2^E (M - 1)^N < M^N$ for $M \ge 2$, $N \ge M(E+1)$ (`pow_two_mul_pow_pred_lt_pow`).
2. **[`Erdos624/EvenSubspace.lean`](Erdos624/EvenSubspace.lean)**: Ground set `Ground k := GF k × GF k` where `GF k := GaloisField 2 (4 * k)` ($|X| = 2^{8k}$, $\dim_{\mathbb{F}_2} X = 8k$), even-weight subspace `evenSubspace T` ($\dim = |T| - 1$), surjectivity of the evaluation map `evalMap` (`evalMap_surjective`), and canonical order decomposition of every $(8k+26)$-subset $A_0$ into an $8$-element prefix, a separator element, and an $(8k+17)$-element tail.
3. **[`Erdos624/RatioCovering.lean`](Erdos624/RatioCovering.lean)**: Two-stage ratio coloring `ratioColor`, line preimage `KSub` and kernel `KZero` dimension bounds (`ratio_dim_bounds`), and the deterministic hitting lemma (`exists_evenSupp_ratioColor_eq`): avoiding low-rank `EventA` and `EventB` guarantees every second coordinate $c_2 \in \mathbb{F}_{2^{4k}}$ is hit with nonzero denominators.
4. **[`Erdos624/BaseColoring.lean`](Erdos624/BaseColoring.lean)**: Two-stage pure-`ℕ` union bounds producing deterministic hashes $\omega_1$ (`exists_stage1`) and $\omega_2$ (`exists_stage2`), yielding a base coloring `baseColor` on subsets of size $< 8k + 26$ (using `ratioColor` on odd subsets and `Prod.swap ∘ ratioColor` on even subsets $\ge 2$) so that every $(8k+26)$-subset $A_0$ misses at most $(9k)^2 = 81k^2$ colors (`exists_base_coloring`).
5. **[`Erdos624/RepairAndMain.lean`](Erdos624/RepairAndMain.lean)**: Step 3 repair coloring on $(8k+26)$-subsets using the pure-`ℕ` Bernoulli union bound over all $(8k+31)$-subsets $Y$ and colors $c$ (`exists_full_coloring_ground`), bijection transport to `Fin (2 ^ (8 * k))` (`existsEventuallySurjective_pow_two`, `H_pow_two_le`), and final refutation (`not_erdos_624`).

## Attribution & Context

- **Primary proof formalized**: Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer, *A constant-gap bound for the Erdős–Hajnal set-mapping problem* (12 November 2026, [`Ghuffy1/erdos624-jsp-submission`](https://github.com/Ghuffy1/erdos624-jsp-submission)), disproving Erdős Problem 624 via two-stage finite-field ratio hashing and random repair. Note that the authors' repository (`v4.35.0-rc2`) and Jensen Kohlmeyer's (`JenW1N`) [Conjectures.io submission](https://conjectures.io/results/6f349986-c876-4902-8b27-52f19652d5cb) already include Lean 4 formalizations; this repository is an independent, streamlined source-based Lean 4 (`v4.36.0`) Palomar-packaged formalization proving $H(2^{8k}) \le 8k + 31$ for $k \ge 30$ via pure-`ℕ` counting without measure theory, and makes no claim of mathematical originality.
- **Problem statement**: P. Erdős and A. Hajnal, *On a combinatorial problem*, Mat. Lapok 19 (1968), 345–348; [Erdős Problems #624](https://www.erdosproblems.com/624).

## Build & Verification

```bash
lake --wfail build Erdos624 Solution AxiomAudit
lake build Challenge
lake env lean -DwarningAsError=true AxiomAudit.lean
```

All exported theorems depend strictly on Lean 4's three standard axioms `[propext, Classical.choice, Quot.sound]` (recorded in [`AXIOM_AUDIT.log`](AXIOM_AUDIT.log)).

## License

Apache License 2.0 ([`LICENSE`](LICENSE)).
