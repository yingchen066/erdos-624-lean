/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Erdos624
public import Solution

/-!
# Axiom Audit for `Erdos624` and `Solution`

Verifies that the disproof of Erdős Problem 624 (`Erdos624Challenge.erdos_624`) and its
core supporting theorems in `Erdos624` depend solely on standard Lean 4 logical axioms
(`[propext, Classical.choice, Quot.sound]`):
- `0 sorryAx`
- `0 Lean.ofReduceBool` / `0 Lean.trustCompiler` (`0 native_decide`)
- `0` custom axioms
-/

@[expose] public section

#print axioms Erdos624.exists_base_coloring
#print axioms Erdos624.existsEventuallySurjective_pow_two
#print axioms Erdos624.H_pow_two_le
#print axioms Erdos624.not_erdos_624
#print axioms Erdos624Challenge.erdos_624
