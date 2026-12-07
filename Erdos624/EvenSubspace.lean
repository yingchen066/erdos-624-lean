/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Galois Field Ground Set, Even-Cardinality Subspace, and Order Decomposition

For each scale parameter `k ≥ 1`:
* `GF k := GaloisField 2 (4 * k)` is the finite field $\mathbb{F}_{2^{4k}}$ of dimension $4k$
  over $\mathbb{F}_2$.
* `Ground k := GF k × GF k` is the ground set of size $2^{8k}$ and $\mathbb{F}_2$-dimension $8k$,
  equipped with a canonical linear order transferred from `Fin (2^(8*k))`.
* For any finite subset `T`, `evenSubspace T` is the kernel of the coordinate-sum map
  `T → ZMod 2` (of dimension `#T - 1` when `T.Nonempty`), whose elements correspond to
  even-cardinality subsets of `T` via `evenSupp`.
* `evalMap_surjective` (Lemma B1): evaluating linear combinations on `evenSubspace T` gives a
  surjective `ZMod 2`-linear map `(α → M) →ₗ[ZMod 2] (evenSubspace T →ₗ[ZMod 2] M)`.
* Order decomposition of any `A₀ : Finset (Ground k)` of size `baseSize k = 8 * k + 26` into:
  - `prefixSet` (`8` smallest elements),
  - `separator` (`9`-th smallest element),
  - `tailSet` (`8 * k + 17` largest elements),
  with clean recovery of odd subsets `{z} ∪ B` and even subsets `{z, sep} ∪ B`.
-/

@[expose] public section

namespace Erdos624

open Finset

/-! ### Global Parameters -/

/-- Number of prefix elements `R = 8`. -/
def RParam : ℕ := 8

/-- Tail size `L = 8 * k + 17`. -/
def tailSize (k : ℕ) : ℕ := 8 * k + 17

/-- Base set size `m₀ = 8 * k + 26 = 8 + 1 + (8 * k + 17)`. -/
def baseSize (k : ℕ) : ℕ := 8 * k + 26

/-- Bad-slope threshold `t = 9 * k`. -/
def badThresh (k : ℕ) : ℕ := 9 * k

/-- Missing-color upper bound `M = 81 * k ^ 2`. -/
def repairBound (k : ℕ) : ℕ := 81 * k ^ 2

/-- Repair slack `r = 5`. -/
def repairSlack : ℕ := 5

/-- Target subset size `m = 8 * k + 31 = m₀ + 5`. -/
def targetSize (k : ℕ) : ℕ := 8 * k + 31

/-! ### Galois Field and Ground Set -/

/-- The finite field $\mathbb{F}_{2^{4k}}$. -/
abbrev GF (k : ℕ) : Type := GaloisField 2 (4 * k)

/-- The ground set $X = \mathbb{F}_{2^{4k}} \times \mathbb{F}_{2^{4k}}$ of size $2^{8k}$. -/
abbrev Ground (k : ℕ) : Type := GF k × GF k

/-- Canonical `Fintype` instance on `GF k`. -/
noncomputable instance instFintypeGF (k : ℕ) : Fintype (GF k) :=
  Fintype.ofFinite (GF k)

/-- Canonical `DecidableEq` instance on `GF k`. -/
noncomputable instance instDecidableEqGF (k : ℕ) : DecidableEq (GF k) :=
  Function.Injective.decidableEq (Fintype.equivFin (GF k)).injective

/-- Canonical `LinearOrder` on `Ground k`, with `DecidableEq` matching `Prod`'s instance. -/
noncomputable instance instLinearOrderGround (k : ℕ) : LinearOrder (Ground k) :=
  let lo := LinearOrder.lift' (Fintype.equivFin (Ground k)) (Fintype.equivFin (Ground k)).injective
  { lo with
    toDecidableEq := inferInstance
    compare_eq_compareOfLessAndEq := fun a b => by
      convert lo.compare_eq_compareOfLessAndEq a b }

theorem finrank_gf {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank (ZMod 2) (GF k) = 4 * k :=
  GaloisField.finrank 2 (by omega)

theorem card_gf {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (GF k) = 2 ^ (4 * k) := by
  rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (4 * k) (by omega)]

theorem finrank_ground {k : ℕ} (hk : 1 ≤ k) :
    Module.finrank (ZMod 2) (Ground k) = 8 * k := by
  rw [Module.finrank_prod, finrank_gf hk]
  omega

theorem card_ground {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (Ground k) = 2 ^ (8 * k) := by
  rw [Fintype.card_prod, card_gf hk, ← pow_add]
  congr 1
  omega

/-- Bijection between `Ground k` and `Fin (2 ^ (8 * k))` for `k ≥ 1`. -/
noncomputable def groundEquiv {k : ℕ} (hk : 1 ≤ k) : Ground k ≃ Fin (2 ^ (8 * k)) :=
  Fintype.equivFinOfCardEq (card_ground hk)

/-! ### Even-Cardinality Subspace `evenSubspace T` -/

section EvenSubspace

variable {α : Type*}

/-- Coordinate-sum functional `c ↦ ∑ x : T, c x` over `ZMod 2`. -/
def paritySum (T : Finset α) : (T → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun c := ∑ x : T, c x
  map_add' c₁ c₂ := Finset.sum_add_distrib
  map_smul' r c := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum]

/-- The subspace of `T → ZMod 2` consisting of vectors of even Hamming weight. -/
def evenSubspace (T : Finset α) : Submodule (ZMod 2) (T → ZMod 2) :=
  LinearMap.ker (paritySum T)

theorem mem_evenSubspace_iff {T : Finset α} {c : T → ZMod 2} :
    c ∈ evenSubspace T ↔ ∑ x : T, c x = 0 :=
  Iff.rfl

theorem paritySum_surjective [DecidableEq α] {T : Finset α} (hT : T.Nonempty) :
    Function.Surjective (paritySum T) := by
  obtain ⟨t₀, ht₀⟩ := hT
  intro y
  refine ⟨Pi.single ⟨t₀, ht₀⟩ y, ?_⟩
  simp [paritySum]

/-- Dimension of `evenSubspace T` is `#T - 1` whenever `T` is nonempty. -/
theorem finrank_evenSubspace [DecidableEq α] {T : Finset α} (hT : T.Nonempty) :
    Module.finrank (ZMod 2) (evenSubspace T) = #T - 1 := by
  have h1 := LinearMap.finrank_range_add_finrank_ker (paritySum T)
  have hrange : LinearMap.range (paritySum T) = ⊤ :=
    LinearMap.range_eq_top.mpr (paritySum_surjective hT)
  rw [hrange, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at h1
  change 1 + Module.finrank (ZMod 2) (evenSubspace T) = #T at h1
  omega

/-- The support of a vector `v ∈ evenSubspace T` as a `Finset α` subset of `T`. -/
def evenSupp (T : Finset α) (v : evenSubspace T) : Finset α :=
  (Finset.univ.filter (fun x : T => v.1 x = 1)).map ⟨Subtype.val, Subtype.val_injective⟩

theorem evenSupp_subset {T : Finset α} (v : evenSubspace T) :
    evenSupp T v ⊆ T := by
  intro x hx
  simp only [evenSupp, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk] at hx
  obtain ⟨⟨y, hy⟩, _, rfl⟩ := hx
  exact hy

/-- Every `v ∈ evenSubspace T` has even support size. -/
theorem even_card_evenSupp {T : Finset α} (v : evenSubspace T) :
    Even #(evenSupp T v) := by
  have hsum : ∑ x : T, v.1 x = (#(evenSupp T v) : ZMod 2) := by
    have hcard : #(evenSupp T v) = #(Finset.univ.filter (fun x : T => v.1 x = 1)) :=
      Finset.card_map _
    rw [hcard, ← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun x : T => v.1 x = 1)]
    have h1 : ∑ x ∈ Finset.univ.filter (fun x : T => v.1 x = 1), v.1 x =
        (#(Finset.univ.filter (fun x : T => v.1 x = 1)) : ZMod 2) := by
      rw [Finset.sum_congr rfl (fun x hx => (Finset.mem_filter.mp hx).2)]
      simp
    have h2 : ∑ x ∈ Finset.univ.filter (fun x : T => ¬ v.1 x = 1), v.1 x = 0 := by
      refine Finset.sum_eq_zero (fun x hx => ?_)
      have hne : v.1 x ≠ 1 := (Finset.mem_filter.mp hx).2
      generalize hc : v.1 x = c at hne ⊢
      fin_cases c
      · rfl
      · exact absurd rfl hne
    rw [h1, h2, add_zero]
  have hzero : (#(evenSupp T v) : ZMod 2) = 0 := by
    rw [← hsum]
    exact v.2
  have hdvd : 2 ∣ #(evenSupp T v) := (ZMod.natCast_eq_zero_iff _ 2).mp hzero
  exact even_iff_two_dvd.mpr hdvd

/-- Linear combination of `f` against `v ∈ evenSubspace T` equals the subset sum over `evenSupp T v`. -/
theorem sum_evenSupp {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {T : Finset α} (f : α → M) (v : evenSubspace T) :
    ∑ x ∈ evenSupp T v, f x = ∑ x : T, v.1 x • f x.1 := by
  unfold evenSupp
  rw [Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  symm
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := fun x : T => v.1 x = 1)]
  have h1 : ∑ x ∈ Finset.univ.filter (fun x : T => v.1 x = 1), v.1 x • f x.1 =
      ∑ x ∈ Finset.univ.filter (fun x : T => v.1 x = 1), f x.1 := by
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [(Finset.mem_filter.mp hx).2, one_smul]
  have h2 : ∑ x ∈ Finset.univ.filter (fun x : T => ¬ v.1 x = 1), v.1 x • f x.1 = 0 := by
    refine Finset.sum_eq_zero (fun x hx => ?_)
    have hne : v.1 x ≠ 1 := (Finset.mem_filter.mp hx).2
    have hv0 : v.1 x = 0 := by
      generalize h : v.1 x = c at hne ⊢
      fin_cases c
      · rfl
      · exact absurd rfl hne
    rw [hv0, zero_smul]
  rw [h1, h2, add_zero]

/-! ### Lemma B1: Surjectivity of `evalMap` -/

/-- The `ZMod 2`-linear map sending a valuation `f : α → M` to the linear map
`v ↦ ∑ x : T, v.1 x • f x.1` on `evenSubspace T`. -/
def evalMap (T : Finset α) (M : Type*) [AddCommGroup M] [Module (ZMod 2) M] :
    (α → M) →ₗ[ZMod 2] (evenSubspace T →ₗ[ZMod 2] M) where
  toFun f :=
    { toFun := fun v => ∑ x : T, v.1 x • f x.1
      map_add' := fun v w => by
        simp only [Submodule.coe_add, Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v => by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_assoc, RingHom.id_apply,
          ← Finset.smul_sum] }
  map_add' f₁ f₂ := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply, smul_add,
      Finset.sum_add_distrib]
  map_smul' r f := by
    ext v
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      RingHom.id_apply, smul_comm _ r, ← Finset.smul_sum]

theorem evalMap_apply_eq_sum {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (T : Finset α) (f : α → M) (v : evenSubspace T) :
    evalMap T M f v = ∑ x ∈ evenSupp T v, f x :=
  (sum_evenSupp f v).symm

/-- Lemma B1: `evalMap T M` is surjective onto `evenSubspace T →ₗ[ZMod 2] M`. -/
theorem evalMap_surjective [DecidableEq α] (T : Finset α) (M : Type*)
    [AddCommGroup M] [Module (ZMod 2) M] :
    Function.Surjective (evalMap T M) := by
  intro φ
  rcases T.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · refine ⟨0, ?_⟩
    ext v
    have hv : v = 0 := by
      ext ⟨x, hx⟩
      exact absurd hx (Finset.notMem_empty x)
    subst hv
    simp
  · let t₀' : T := ⟨t₀, ht₀⟩
    let basisVec : T → evenSubspace T := fun t =>
      ⟨Pi.single t 1 + Pi.single t₀' 1, by
        rw [mem_evenSubspace_iff]
        simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single']
        simp only [Finset.mem_univ, ↓reduceIte]
        decide⟩
    let f : α → M := fun x =>
      if hx : x ∈ T then φ (basisVec ⟨x, hx⟩) else 0
    refine ⟨f, ?_⟩
    ext v
    have hv_decomp : v = ∑ t : T, v.1 t • basisVec t := by
      ext x
      have hval : (↑(∑ t : T, v.1 t • basisVec t) : T → ZMod 2) x =
          ∑ t : T, v.1 t • (basisVec t).1 x := by
        rw [Submodule.coe_sum, Finset.sum_apply]
        simp only [SetLike.val_smul, Pi.smul_apply]
      rw [hval]
      simp only [basisVec, Pi.add_apply, smul_add, Finset.sum_add_distrib]
      have h1 : ∑ t : T, v.1 t • Pi.single (M := fun _ : T => ZMod 2) t (1 : ZMod 2) x = v.1 x := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro b _ hbx
          simp [Pi.single_eq_of_ne (Ne.symm hbx)]
        · intro hx'
          exact absurd (Finset.mem_univ x) hx'
      have h2 : ∑ t : T, v.1 t • Pi.single (M := fun _ : T => ZMod 2) t₀' (1 : ZMod 2) x = 0 := by
        rw [← Finset.sum_smul]
        have hv0 : ∑ t : T, v.1 t = 0 := v.2
        rw [hv0, zero_smul]
      rw [h1, h2, add_zero]
    conv_rhs => rw [hv_decomp]
    rw [map_sum]
    simp only [evalMap, LinearMap.coe_mk, AddHom.coe_mk, map_smul, f]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    simp [t.2]

end EvenSubspace

/-! ### Order Decomposition of `A₀` of size `baseSize k = 8 * k + 26` -/

section OrderDecomposition

variable {k : ℕ}

/-- The `8` smallest elements of `A₀` (`#A₀ = 8 * k + 26`). -/
noncomputable def prefixSet (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k) :
    Finset (Ground k) :=
  Finset.univ.image (fun i : Fin RParam =>
    A₀.orderEmbOfFin hA₀ ⟨i.1, by simp [RParam, baseSize]; omega⟩)

/-- The `9`-th smallest element (index `8`) of `A₀`, separating `prefixSet` and `tailSet`. -/
noncomputable def separator (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k) : Ground k :=
  A₀.orderEmbOfFin hA₀ ⟨RParam, by unfold RParam baseSize; omega⟩

/-- The `8 * k + 17` largest elements of `A₀`. -/
noncomputable def tailSet (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k) :
    Finset (Ground k) :=
  Finset.univ.image (fun i : Fin (tailSize k) =>
    A₀.orderEmbOfFin hA₀ ⟨RParam + 1 + i.1, by simp [RParam, tailSize, baseSize]; omega⟩)

theorem card_prefixSet (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k) :
    #(prefixSet A₀ hA₀) = RParam := by
  unfold prefixSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have := (A₀.orderEmbOfFin hA₀).injective hij
    exact Fin.ext (by simpa using congrArg Fin.val this)

theorem card_tailSet (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k) :
    #(tailSet A₀ hA₀) = tailSize k := by
  unfold tailSet
  rw [Finset.card_image_of_injective]
  · simp
  · intro i j hij
    have := (A₀.orderEmbOfFin hA₀).injective hij
    have hval : RParam + 1 + i.1 = RParam + 1 + j.1 := by simpa using congrArg Fin.val this
    exact Fin.ext (by omega)

theorem tailSet_nonempty (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k) :
    (tailSet A₀ hA₀).Nonempty := by
  rw [← Finset.card_pos, card_tailSet]
  simp [tailSize]

theorem finrank_evenSubspace_tailSet (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k) :
    Module.finrank (ZMod 2) (evenSubspace (tailSet A₀ hA₀)) = 8 * k + 16 := by
  rw [finrank_evenSubspace (tailSet_nonempty A₀ hA₀), card_tailSet]
  simp [tailSize]

theorem prefixSet_subset (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k) :
    prefixSet A₀ hA₀ ⊆ A₀ := by
  intro x hx
  simp only [prefixSet, Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨i, rfl⟩ := hx
  exact Finset.orderEmbOfFin_mem A₀ hA₀ _

theorem separator_mem (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k) :
    separator A₀ hA₀ ∈ A₀ :=
  Finset.orderEmbOfFin_mem A₀ hA₀ _

theorem tailSet_subset (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k) :
    tailSet A₀ hA₀ ⊆ A₀ := by
  intro x hx
  simp only [tailSet, Finset.mem_image, Finset.mem_univ, true_and] at hx
  obtain ⟨i, rfl⟩ := hx
  exact Finset.orderEmbOfFin_mem A₀ hA₀ _

theorem prefix_lt_separator (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k)
    {z : Ground k} (hz : z ∈ prefixSet A₀ hA₀) :
    z < separator A₀ hA₀ := by
  simp only [prefixSet, Finset.mem_image, Finset.mem_univ, true_and] at hz
  obtain ⟨i, rfl⟩ := hz
  unfold separator
  exact (A₀.orderEmbOfFin hA₀).strictMono (Fin.mk_lt_mk.mpr i.2)

theorem separator_lt_tail (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k)
    {b : Ground k} (hb : b ∈ tailSet A₀ hA₀) :
    separator A₀ hA₀ < b := by
  simp only [tailSet, Finset.mem_image, Finset.mem_univ, true_and] at hb
  obtain ⟨i, rfl⟩ := hb
  unfold separator
  exact (A₀.orderEmbOfFin hA₀).strictMono (Fin.mk_lt_mk.mpr (by omega))

theorem prefix_lt_tail (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k)
    {z b : Ground k} (hz : z ∈ prefixSet A₀ hA₀) (hb : b ∈ tailSet A₀ hA₀) :
    z < b :=
  lt_trans (prefix_lt_separator A₀ hA₀ hz) (separator_lt_tail A₀ hA₀ hb)

/-- Recovery of `z` and `B` from `S = insert z B` when `z ∈ prefixSet` and `B ⊆ tailSet`. -/
theorem oddSubset_props (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k)
    {z : Ground k} (hz : z ∈ prefixSet A₀ hA₀)
    {B : Finset (Ground k)} (hB : B ⊆ tailSet A₀ hA₀) (hBeven : Even #B) :
    let S := insert z B
    S ⊆ A₀ ∧ #S < baseSize k ∧ Odd #S ∧
      ∃ (hS : S.Nonempty), S.min' hS = z ∧ S.erase z = B := by
  intro S
  have hzB : z ∉ B := fun hzB => lt_irrefl z (prefix_lt_tail A₀ hA₀ hz (hB hzB))
  have hcard : #S = #B + 1 := Finset.card_insert_of_notMem hzB
  have hBle : #B ≤ tailSize k := by
    calc #B ≤ #(tailSet A₀ hA₀) := Finset.card_le_card hB
      _ = tailSize k := card_tailSet A₀ hA₀
  have hSsub : S ⊆ A₀ := Finset.insert_subset (prefixSet_subset A₀ hA₀ hz)
    (hB.trans (tailSet_subset A₀ hA₀))
  have hSlt : #S < baseSize k := by
    simp only [tailSize, baseSize] at hBle ⊢
    omega
  have hSodd : Odd #S := by
    rw [hcard]
    exact hBeven.add_one
  have hSne : S.Nonempty := Finset.insert_nonempty z B
  have hmin : S.min' hSne = z := by
    apply le_antisymm
    · exact Finset.min'_le S z (Finset.mem_insert_self z B)
    · rw [Finset.le_min'_iff]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxB
      · exact le_rfl
      · exact (prefix_lt_tail A₀ hA₀ hz (hB hxB)).le
  have herase : S.erase z = B := Finset.erase_insert hzB
  exact ⟨hSsub, hSlt, hSodd, hSne, hmin, herase⟩

/-- Recovery of `z`, `separator`, and `B` from `S = insert z (insert (separator A₀ hA₀) B)`. -/
theorem evenSubset_props (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k)
    {z : Ground k} (hz : z ∈ prefixSet A₀ hA₀)
    {B : Finset (Ground k)} (hB : B ⊆ tailSet A₀ hA₀) (hBeven : Even #B) :
    let sep := separator A₀ hA₀
    let S := insert z (insert sep B)
    S ⊆ A₀ ∧ #S < baseSize k ∧ ¬ Odd #S ∧ 2 ≤ #S ∧
      ∃ (hS : S.Nonempty), S.min' hS = z ∧
        ∃ (hS' : (S.erase z).Nonempty), (S.erase z).min' hS' = sep ∧
          (S.erase z).erase sep = B := by
  intro sep S
  have hsepB : sep ∉ B := fun h => lt_irrefl sep (separator_lt_tail A₀ hA₀ (hB h))
  have hzsep : z ≠ sep := (prefix_lt_separator A₀ hA₀ hz).ne
  have hzB : z ∉ B := fun h => lt_irrefl z (prefix_lt_tail A₀ hA₀ hz (hB h))
  have hz_ins : z ∉ insert sep B := by
    simp [hzsep, hzB]
  have hcard : #S = #B + 2 := by
    rw [Finset.card_insert_of_notMem hz_ins, Finset.card_insert_of_notMem hsepB]
  have hBle : #B ≤ tailSize k := by
    calc #B ≤ #(tailSet A₀ hA₀) := Finset.card_le_card hB
      _ = tailSize k := card_tailSet A₀ hA₀
  have hSsub : S ⊆ A₀ :=
    Finset.insert_subset (prefixSet_subset A₀ hA₀ hz)
      (Finset.insert_subset (separator_mem A₀ hA₀) (hB.trans (tailSet_subset A₀ hA₀)))
  have hSlt : #S < baseSize k := by
    simp only [tailSize, baseSize] at hBle ⊢
    omega
  have hSeven : Even #S := by
    rw [hcard]
    obtain ⟨c, hc⟩ := hBeven
    exact ⟨c + 1, by omega⟩
  have hSnotOdd : ¬ Odd #S := Nat.not_odd_iff_even.mpr hSeven
  have hSge2 : 2 ≤ #S := by omega
  have hSne : S.Nonempty := Finset.insert_nonempty z _
  have hmin1 : S.min' hSne = z := by
    apply le_antisymm
    · exact Finset.min'_le S z (Finset.mem_insert_self z _)
    · rw [Finset.le_min'_iff]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact le_rfl
      · rcases Finset.mem_insert.mp hx' with rfl | hxB
        · exact (prefix_lt_separator A₀ hA₀ hz).le
        · exact (prefix_lt_tail A₀ hA₀ hz (hB hxB)).le
  have herase1 : S.erase z = insert sep B := Finset.erase_insert hz_ins
  have hS'ne : (S.erase z).Nonempty := by
    rw [herase1]
    exact Finset.insert_nonempty sep B
  have hmin2 : (S.erase z).min' hS'ne = sep := by
    apply le_antisymm
    · exact Finset.min'_le _ sep (by rw [herase1]; exact Finset.mem_insert_self sep B)
    · rw [Finset.le_min'_iff]
      intro x hx
      rw [herase1] at hx
      rcases Finset.mem_insert.mp hx with rfl | hxB
      · exact le_rfl
      · exact (separator_lt_tail A₀ hA₀ (hB hxB)).le
  have herase2 : (S.erase z).erase sep = B := by
    rw [herase1, Finset.erase_insert hsepB]
  exact ⟨hSsub, hSlt, hSnotOdd, hSge2, hSne, hmin1, hS'ne, hmin2, herase2⟩

end OrderDecomposition

end Erdos624
