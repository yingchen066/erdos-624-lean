/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Erdos624.LinearAlgebraCounting
public import Erdos624.EvenSubspace

/-!
# Ratio Covering and Two-Stage Linear-Algebraic Hitting Lemmas

This module defines the ratio coloring map `ratioColor` and proves the deterministic
linear-algebraic covering lemmas:

* `slopeDiff c` and `lineSubmodule c`: the `4*k`-dimensional `ZMod 2`-subspace
  `{(c * y, y) | y : GF k}` of `Ground k = GF k × GF k`.
* `KSub Φ₁ c₁` and `KZero Φ₁`: the preimage of `lineSubmodule c₁` and the kernel of `Φ₁`.
* `ratio_dim_bounds` (Lemma C1): when `finrank (range Φ₁) ≥ 5 * k + 1` on an
  `(8 * k + 16)`-dimensional space `W`, for every `c₁ : GF k`:
  `t₁ ≥ 4 * k + 16`, `k + 1 ≤ t₁ - t₀ ≤ 4 * k`, and `t₀ - (4 * k - (t₁ - t₀)) = t₁ - 4 * k ≥ 16`.
* `EventA` and `EventB`: the two low-rank bad events on `Φ₂ : KSub Φ₁ c₁ →ₗ[ZMod 2] Ground k`.
* `exists_hit_of_not_eventA_not_eventB` / `exists_evenSupp_ratioColor_eq` (Lemma C2):
  whenever neither `EventA` nor `EventB` holds for `(Φ₁, c₁, Φ₂)`, every `c₂ : GF k` is hit
  by `ratioColor ω₁ ω₂ z B` for some even-sized `B ⊆ T`.
-/

@[expose] public section

namespace Erdos624

open Finset

/-! ### Slope Functional and Line Submodule -/

section Lines

variable {k : ℕ}

/-- The `ZMod 2`-linear functional `(x, y) ↦ x - c * y` whose kernel is the line `x = c * y`. -/
noncomputable def slopeDiff (c : GF k) : Ground k →ₗ[ZMod 2] GF k where
  toFun p := p.1 - c * p.2
  map_add' p q := by
    simp only [Prod.fst_add, Prod.snd_add]
    ring
  map_smul' r p := by
    simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_sub, mul_smul_comm]

theorem slopeDiff_surjective (c : GF k) : Function.Surjective (slopeDiff c) := fun x =>
  ⟨(x, 0), by simp [slopeDiff]⟩

/-- The `ZMod 2`-subspace `{(c * y, y) | y : GF k} ≤ Ground k`. -/
noncomputable def lineSubmodule (c : GF k) : Submodule (ZMod 2) (Ground k) :=
  LinearMap.ker (slopeDiff c)

theorem mem_lineSubmodule_iff (c : GF k) (p : Ground k) :
    p ∈ lineSubmodule c ↔ p.1 = c * p.2 := by
  simp [lineSubmodule, slopeDiff, sub_eq_zero]

theorem finrank_lineSubmodule (hk : 1 ≤ k) (c : GF k) :
    Module.finrank (ZMod 2) (lineSubmodule c) = 4 * k := by
  have h := LinearMap.finrank_range_add_finrank_ker (slopeDiff c)
  have hrange : LinearMap.range (slopeDiff c) = ⊤ :=
    LinearMap.range_eq_top.mpr (slopeDiff_surjective c)
  rw [hrange, finrank_top, finrank_gf hk, finrank_ground hk] at h
  change 4 * k + Module.finrank (ZMod 2) (lineSubmodule c) = 8 * k at h
  omega

end Lines

/-! ### Ratio Coloring Function -/

section RatioColor

variable {k : ℕ}

/-- Subset sum under the first-stage hash `ω₁ z`. -/
noncomputable def Hsum (ω₁ : Ground k → Ground k → Ground k) (z : Ground k) (B : Finset (Ground k)) :
    Ground k :=
  ∑ x ∈ B, ω₁ z x

/-- Subset sum under the second-stage hash `ω₂ c₁`. -/
noncomputable def Msum (ω₂ : GF k → Ground k → Ground k) (c₁ : GF k) (B : Finset (Ground k)) :
    Ground k :=
  ∑ x ∈ B, ω₂ c₁ x

/-- Two-stage ratio coloring `g_z(B) = (c₁, c₂)` where `c₁ = H₁(z, B) / H₂(z, B)` and
`c₂ = M₁(c₁, B) / M₂(c₁, B)`. -/
noncomputable def ratioColor
    (ω₁ : Ground k → Ground k → Ground k)
    (ω₂ : GF k → Ground k → Ground k)
    (z : Ground k) (B : Finset (Ground k)) : Ground k :=
  let h := Hsum ω₁ z B
  let c₁ := h.1 / h.2
  let m := Msum ω₂ c₁ B
  (c₁, m.1 / m.2)

theorem ratioColor_eq_of_ratios
    (ω₁ : Ground k → Ground k → Ground k)
    (ω₂ : GF k → Ground k → Ground k)
    (z : Ground k) (B : Finset (Ground k)) (c₁ c₂ : GF k)
    (hh : (Hsum ω₁ z B).1 = c₁ * (Hsum ω₁ z B).2) (hh2 : (Hsum ω₁ z B).2 ≠ 0)
    (hm : (Msum ω₂ c₁ B).1 = c₂ * (Msum ω₂ c₁ B).2) (hm2 : (Msum ω₂ c₁ B).2 ≠ 0) :
    ratioColor ω₁ ω₂ z B = (c₁, c₂) := by
  unfold ratioColor
  have hc₁ : (Hsum ω₁ z B).1 / (Hsum ω₁ z B).2 = c₁ := by
    rw [hh, mul_div_cancel_right₀ c₁ hh2]
  have hc₂ : (Msum ω₂ c₁ B).1 / (Msum ω₂ c₁ B).2 = c₂ := by
    rw [hm, mul_div_cancel_right₀ c₂ hm2]
  simp only [hc₁, hc₂]

end RatioColor

/-! ### Subspaces `KSub`, `KZero` and Lemma C1 -/

section CoveringLemmas

variable {k : ℕ} {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]

/-- Preimage `K(c₁) = {v ∈ W | Φ₁ v ∈ lineSubmodule c₁}`. -/
noncomputable def KSub (Φ₁ : W →ₗ[ZMod 2] Ground k) (c₁ : GF k) : Submodule (ZMod 2) W :=
  LinearMap.ker ((slopeDiff c₁).comp Φ₁)

/-- Kernel `K₀ = ker Φ₁`. -/
noncomputable def KZero (Φ₁ : W →ₗ[ZMod 2] Ground k) : Submodule (ZMod 2) W :=
  LinearMap.ker Φ₁

theorem mem_KSub_iff (Φ₁ : W →ₗ[ZMod 2] Ground k) (c₁ : GF k) (v : W) :
    v ∈ KSub Φ₁ c₁ ↔ (Φ₁ v).1 = c₁ * (Φ₁ v).2 := by
  simp [KSub, slopeDiff, sub_eq_zero]

theorem KZero_le_KSub (Φ₁ : W →ₗ[ZMod 2] Ground k) (c₁ : GF k) :
    KZero Φ₁ ≤ KSub Φ₁ c₁ := by
  intro v hv
  rw [KZero, LinearMap.mem_ker] at hv
  rw [KSub, LinearMap.mem_ker, LinearMap.comp_apply, hv, map_zero]

/-- `K₀` viewed as a submodule of `KSub Φ₁ c₁`. -/
noncomputable def KZeroInK (Φ₁ : W →ₗ[ZMod 2] Ground k) (c₁ : GF k) :
    Submodule (ZMod 2) (KSub Φ₁ c₁) :=
  (KZero Φ₁).comap (KSub Φ₁ c₁).subtype

/-- `KZeroInK Φ₁ c₁` is linearly equivalent to `KZero Φ₁`. -/
noncomputable def KZeroInKEquiv (Φ₁ : W →ₗ[ZMod 2] Ground k) (c₁ : GF k) :
    KZeroInK Φ₁ c₁ ≃ₗ[ZMod 2] KZero Φ₁ where
  toFun u := ⟨u.1.1, u.2⟩
  invFun u := ⟨⟨u.1, KZero_le_KSub Φ₁ c₁ u.2⟩, u.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem finrank_KZeroInK (Φ₁ : W →ₗ[ZMod 2] Ground k) (c₁ : GF k) :
    Module.finrank (ZMod 2) (KZeroInK Φ₁ c₁) = Module.finrank (ZMod 2) (KZero Φ₁) :=
  (KZeroInKEquiv Φ₁ c₁).finrank_eq

/-- Lemma C1: Dimension bounds for `KSub Φ₁ c₁` and `KZero Φ₁` when `rank Φ₁ ≥ 5 * k + 1`
on an `(8 * k + 16)`-dimensional space `W`. -/
theorem ratio_dim_bounds [Finite W] (hk : 1 ≤ k) (hW : Module.finrank (ZMod 2) W = 8 * k + 16)
    (Φ₁ : W →ₗ[ZMod 2] Ground k)
    (hrank : 5 * k + 1 ≤ Module.finrank (ZMod 2) (LinearMap.range Φ₁))
    (c₁ : GF k) :
    let t₁ := Module.finrank (ZMod 2) (KSub Φ₁ c₁)
    let t₀ := Module.finrank (ZMod 2) (KZero Φ₁)
    4 * k + 16 ≤ t₁ ∧
      t₀ ≤ t₁ ∧
      k + 1 ≤ t₁ - t₀ ∧
      t₁ - t₀ ≤ 4 * k ∧
      t₀ - (4 * k - (t₁ - t₀)) = t₁ - 4 * k ∧
      16 ≤ t₁ - 4 * k := by
  intro t₁ t₀
  -- 1. t₁ ≥ 4 * k + 16 via rank-nullity on (slopeDiff c₁) ∘ Φ₁ : W →ₗ GF k
  have ht₁ : 4 * k + 16 ≤ t₁ := by
    have h1 := LinearMap.finrank_range_add_finrank_ker ((slopeDiff c₁).comp Φ₁)
    have hle : Module.finrank (ZMod 2) (LinearMap.range ((slopeDiff c₁).comp Φ₁)) ≤ 4 * k := by
      calc Module.finrank (ZMod 2) (LinearMap.range ((slopeDiff c₁).comp Φ₁))
          ≤ Module.finrank (ZMod 2) (GF k) := Submodule.finrank_le _
        _ = 4 * k := finrank_gf hk
    change Module.finrank (ZMod 2) (LinearMap.range ((slopeDiff c₁).comp Φ₁)) + t₁ =
      Module.finrank (ZMod 2) W at h1
    omega
  -- 2. t₀ ≤ t₁ since K₀ ≤ K(c₁)
  have ht₀_le : t₀ ≤ t₁ := Submodule.finrank_mono (KZero_le_KSub Φ₁ c₁)
  -- 3. t₀ ≤ 3 * k + 15 via rank-nullity on Φ₁
  have ht₀_upper : t₀ ≤ 3 * k + 15 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker Φ₁
    change Module.finrank (ZMod 2) (LinearMap.range Φ₁) + t₀ = Module.finrank (ZMod 2) W at h1
    omega
  -- 4. t₁ - t₀ ≤ 4 * k via rank-nullity on Φ₁|_{K(c₁)} whose range lies in lineSubmodule c₁
  have hr₁_le : t₁ - t₀ ≤ 4 * k := by
    let φ := Φ₁.domRestrict (KSub Φ₁ c₁)
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    have hker : LinearMap.ker φ = KZeroInK Φ₁ c₁ := by
      ext u
      simp [φ, KZeroInK, KZero]
    have hrange_le : LinearMap.range φ ≤ lineSubmodule c₁ := by
      rintro _ ⟨u, rfl⟩
      rw [mem_lineSubmodule_iff]
      exact (mem_KSub_iff Φ₁ c₁ u.1).mp u.2
    have hrange_dim : Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 4 * k := by
      calc Module.finrank (ZMod 2) (LinearMap.range φ)
          ≤ Module.finrank (ZMod 2) (lineSubmodule c₁) := Submodule.finrank_mono hrange_le
        _ = 4 * k := finrank_lineSubmodule hk c₁
    rw [hker, finrank_KZeroInK] at h1
    change Module.finrank (ZMod 2) (LinearMap.range φ) + t₀ = t₁ at h1
    omega
  refine ⟨ht₁, ht₀_le, by omega, hr₁_le, by omega, by omega⟩

/-! ### Event A, Event B, and Lemma C2 -/

/-- The composed second-stage slope map `Ψ_{c₂} = (slopeDiff c₂) ∘ Φ₂ : K(c₁) →ₗ GF k`. -/
noncomputable def psiMap {Φ₁ : W →ₗ[ZMod 2] Ground k} {c₁ : GF k}
    (Φ₂ : KSub Φ₁ c₁ →ₗ[ZMod 2] Ground k) (c₂ : GF k) :
    KSub Φ₁ c₁ →ₗ[ZMod 2] GF k :=
  (slopeDiff c₂).comp Φ₂

/-- Bad Event A: `rank(Φ₂) ≤ 4 * k`. -/
def EventA {Φ₁ : W →ₗ[ZMod 2] Ground k} {c₁ : GF k}
    (Φ₂ : KSub Φ₁ c₁ →ₗ[ZMod 2] Ground k) : Prop :=
  Module.finrank (ZMod 2) (LinearMap.range Φ₂) ≤ 4 * k

/-- Bad Event B: there exists `c₂ : GF k` with `rank(Ψ_{c₂}|_{K₀}) ≤ 4 * k - r₁`. -/
def EventB (Φ₁ : W →ₗ[ZMod 2] Ground k) (c₁ : GF k)
    (Φ₂ : KSub Φ₁ c₁ →ₗ[ZMod 2] Ground k) : Prop :=
  ∃ c₂ : GF k,
    Module.finrank (ZMod 2) (LinearMap.range ((psiMap Φ₂ c₂).domRestrict (KZeroInK Φ₁ c₁))) ≤
      4 * k - (Module.finrank (ZMod 2) (KSub Φ₁ c₁) - Module.finrank (ZMod 2) (KZero Φ₁))

/-- Lemma C2 (linear-algebraic form): if neither `EventA` nor `EventB` holds for `(Φ₁, c₁, Φ₂)`,
then for every `c₂ : GF k`, there exists `v ∈ KSub Φ₁ c₁` hitting both ratios `(c₁, c₂)` with
nonzero denominators. -/
theorem exists_hit_of_not_eventA_not_eventB [Finite W] (hk : 1 ≤ k)
    (hW : Module.finrank (ZMod 2) W = 8 * k + 16)
    (Φ₁ : W →ₗ[ZMod 2] Ground k)
    (hrank : 5 * k + 1 ≤ Module.finrank (ZMod 2) (LinearMap.range Φ₁))
    (c₁ : GF k) (Φ₂ : KSub Φ₁ c₁ →ₗ[ZMod 2] Ground k)
    (hA : ¬ EventA Φ₂) (hB : ¬ EventB Φ₁ c₁ Φ₂) (c₂ : GF k) :
    ∃ v : KSub Φ₁ c₁,
      (Φ₁ v.1).1 = c₁ * (Φ₁ v.1).2 ∧ (Φ₁ v.1).2 ≠ 0 ∧
      (Φ₂ v).1 = c₂ * (Φ₂ v).2 ∧ (Φ₂ v).2 ≠ 0 := by
  have hdims := ratio_dim_bounds hk hW Φ₁ hrank c₁
  set t₁ := Module.finrank (ZMod 2) (KSub Φ₁ c₁)
  set t₀ := Module.finrank (ZMod 2) (KZero Φ₁)
  rcases hdims with ⟨ht₁, ht₀_le, _, hr₁_le, _, _⟩
  let S : Submodule (ZMod 2) (KSub Φ₁ c₁) := LinearMap.ker (psiMap Φ₂ c₂)
  let U₁ : Submodule (ZMod 2) (KSub Φ₁ c₁) := S ⊓ KZeroInK Φ₁ c₁
  let U₂ : Submodule (ZMod 2) (KSub Φ₁ c₁) := S ⊓ LinearMap.ker Φ₂
  -- Lower bound on dim S: finrank S ≥ t₁ - 4 * k
  have hS_dim : t₁ - 4 * k ≤ Module.finrank (ZMod 2) S := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (psiMap Φ₂ c₂)
    have hle : Module.finrank (ZMod 2) (LinearMap.range (psiMap Φ₂ c₂)) ≤ 4 * k := by
      calc Module.finrank (ZMod 2) (LinearMap.range (psiMap Φ₂ c₂))
          ≤ Module.finrank (ZMod 2) (GF k) := Submodule.finrank_le _
        _ = 4 * k := finrank_gf hk
    change Module.finrank (ZMod 2) (LinearMap.range (psiMap Φ₂ c₂)) +
      Module.finrank (ZMod 2) S = t₁ at h1
    omega
  -- Strict inequality U₁ < S from ¬ EventB
  have hU₁_lt : U₁ < S := by
    apply lt_of_le_of_ne inf_le_left
    intro heq
    have hdim_eq : Module.finrank (ZMod 2) U₁ = Module.finrank (ZMod 2) S :=
      congrArg (fun M : Submodule (ZMod 2) (KSub Φ₁ c₁) => Module.finrank (ZMod 2) M) heq
    -- U₁ is linearly equivalent to ker (psiMap Φ₂ c₂ |_{KZeroInK})
    let ψ₀ := (psiMap Φ₂ c₂).domRestrict (KZeroInK Φ₁ c₁)
    let e : LinearMap.ker ψ₀ ≃ₗ[ZMod 2] U₁ :=
      { toFun := fun u => ⟨u.1.1, ⟨u.2, u.1.2⟩⟩
        invFun := fun u => ⟨⟨u.1, u.2.2⟩, u.2.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hker_dim : Module.finrank (ZMod 2) (LinearMap.ker ψ₀) = Module.finrank (ZMod 2) U₁ :=
      e.finrank_eq
    have h1 := LinearMap.finrank_range_add_finrank_ker ψ₀
    rw [finrank_KZeroInK, hker_dim] at h1
    have hnotB : ¬ Module.finrank (ZMod 2) (LinearMap.range ψ₀) ≤ 4 * k - (t₁ - t₀) :=
      fun hle => hB ⟨c₂, hle⟩
    omega
  -- Strict inequality U₂ < S from ¬ EventA
  have hU₂_lt : U₂ < S := by
    apply lt_of_le_of_ne inf_le_left
    intro heq
    have hdim_eq : Module.finrank (ZMod 2) U₂ = Module.finrank (ZMod 2) S :=
      congrArg (fun M : Submodule (ZMod 2) (KSub Φ₁ c₁) => Module.finrank (ZMod 2) M) heq
    have hU₂_le : Module.finrank (ZMod 2) U₂ ≤ Module.finrank (ZMod 2) (LinearMap.ker Φ₂) :=
      Submodule.finrank_mono inf_le_right
    have h1 := LinearMap.finrank_range_add_finrank_ker Φ₂
    have hnotA : ¬ Module.finrank (ZMod 2) (LinearMap.range Φ₂) ≤ 4 * k := hA
    change Module.finrank (ZMod 2) (LinearMap.range Φ₂) +
      Module.finrank (ZMod 2) (LinearMap.ker Φ₂) = t₁ at h1
    omega
  -- Apply Lemma A1 to find v ∈ S \ (U₁ ∪ U₂)
  obtain ⟨v, hvS, hvU₁, hvU₂⟩ := exists_not_mem_of_lt_of_lt hU₁_lt hU₂_lt
  have h1 : (Φ₁ v.1).1 = c₁ * (Φ₁ v.1).2 := (mem_KSub_iff Φ₁ c₁ v.1).mp v.2
  have h2 : (Φ₁ v.1).2 ≠ 0 := by
    intro hzero
    have h1zero : (Φ₁ v.1).1 = 0 := by rw [h1, hzero, mul_zero]
    have hΦ₁zero : Φ₁ v.1 = 0 := Prod.ext h1zero hzero
    exact hvU₁ ⟨hvS, hΦ₁zero⟩
  have h3 : (Φ₂ v).1 = c₂ * (Φ₂ v).2 := by
    have hmem : psiMap Φ₂ c₂ v = 0 := hvS
    simpa [psiMap, slopeDiff, sub_eq_zero] using hmem
  have h4 : (Φ₂ v).2 ≠ 0 := by
    intro hzero
    have h3zero : (Φ₂ v).1 = 0 := by rw [h3, hzero, mul_zero]
    have hΦ₂zero : Φ₂ v = 0 := Prod.ext h3zero hzero
    exact hvU₂ ⟨hvS, hΦ₂zero⟩
  exact ⟨v, h1, h2, h3, h4⟩

end CoveringLemmas

/-! ### Specialization to `evenSubspace T` and `ratioColor` -/

/-- Lemma C2 (subset-coloring form): on a tail set `T` of size `8 * k + 17`, if `Φ₁` has rank
`≥ 5 * k + 1` and `(Φ₁, c₁, Φ₂)` avoids both `EventA` and `EventB`, then every `(c₁, c₂)` is
realized as `ratioColor ω₁ ω₂ z B` for some even-sized `B ⊆ T`. -/
theorem exists_evenSupp_ratioColor_eq {k : ℕ} (hk : 1 ≤ k)
    (T : Finset (Ground k)) (hT : #T = tailSize k)
    (ω₁ : Ground k → Ground k → Ground k) (ω₂ : GF k → Ground k → Ground k)
    (z : Ground k) (c₁ : GF k)
    (hrank : 5 * k + 1 ≤
      Module.finrank (ZMod 2) (LinearMap.range (evalMap T (Ground k) (ω₁ z))))
    (hA : ¬ EventA ((evalMap T (Ground k) (ω₂ c₁)).domRestrict
      (KSub (evalMap T (Ground k) (ω₁ z)) c₁)))
    (hB : ¬ EventB (evalMap T (Ground k) (ω₁ z)) c₁
      ((evalMap T (Ground k) (ω₂ c₁)).domRestrict
        (KSub (evalMap T (Ground k) (ω₁ z)) c₁)))
    (c₂ : GF k) :
    ∃ B : Finset (Ground k), B ⊆ T ∧ Even #B ∧ ratioColor ω₁ ω₂ z B = (c₁, c₂) := by
  have hTne : T.Nonempty := by
    rw [← Finset.card_pos, hT]
    simp [tailSize]
  have hW : Module.finrank (ZMod 2) (evenSubspace T) = 8 * k + 16 := by
    rw [finrank_evenSubspace hTne, hT]
    simp [tailSize]
  obtain ⟨v, h1, h2, h3, h4⟩ := exists_hit_of_not_eventA_not_eventB hk hW
    (evalMap T (Ground k) (ω₁ z)) hrank c₁
    ((evalMap T (Ground k) (ω₂ c₁)).domRestrict (KSub (evalMap T (Ground k) (ω₁ z)) c₁))
    hA hB c₂
  refine ⟨evenSupp T v.1, evenSupp_subset v.1, even_card_evenSupp v.1, ?_⟩
  apply ratioColor_eq_of_ratios
  · simpa [Hsum, evalMap_apply_eq_sum] using h1
  · simpa [Hsum, evalMap_apply_eq_sum] using h2
  · simpa [Msum, evalMap_apply_eq_sum] using h3
  · simpa [Msum, evalMap_apply_eq_sum] using h4

end Erdos624
