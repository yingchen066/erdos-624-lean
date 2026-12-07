/-
Copyright (c) 2026 Ying Chen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ying Chen
-/
module

public import Erdos624.LinearAlgebraCounting
public import Erdos624.EvenSubspace
public import Erdos624.RatioCovering

/-!
# Two-Stage Probabilistic Base Coloring

This module executes Steps 1 and 2 of the disproof via pure-`ℕ` counting / union bounds:

* `exists_not_bad_of_union_bound`: general pure-`ℕ` probabilistic existence lemma.
* `exists_stage1`: there exists `ω₁ : Ground k → Ground k → Ground k` such that every
  `baseSize k`-subset `A₀` has some prefix element `z ∈ prefixSet A₀ hA₀` with
  `rank (evalMap (tailSet A₀ hA₀) _ (ω₁ z)) ≥ 5 * k + 1`.
* `exists_stage2`: for `k ≥ 30` and fixed `(ω₁, zStar)`, there exists
  `ω₂ : GF k → Ground k → Ground k` such that every `A₀` has strictly fewer than `9 * k` bad
  slopes `c₁` (those satisfying `EventA ∨ EventB`).
* `exists_base_coloring`: combining `baseColor ω₁ ω₂` on odd subsets (`ratioColor`) and even
  subsets (`Prod.swap ∘ ratioColor`) guarantees that every `A₀` of size `8 * k + 26` misses at
  most `81 * k ^ 2` colors among its subsets of size `< 8 * k + 26`.
-/

@[expose] public section

namespace Erdos624

open Finset

/-! ### General Pure-`ℕ` Probabilistic & Surjection Helpers -/

section CountingHelpers

/-- Upper bound `Nat.choose n m ≤ n ^ m`. -/
theorem choose_le_pow_self (n m : ℕ) : Nat.choose n m ≤ n ^ m := by
  have h1 : m.factorial * Nat.choose n m = n.descFactorial m :=
    Nat.descFactorial_eq_factorial_mul_choose n m |>.symm
  have h2 : Nat.choose n m ≤ n.descFactorial m := by
    calc Nat.choose n m
        = 1 * Nat.choose n m := (one_mul _).symm
      _ ≤ m.factorial * Nat.choose n m := Nat.mul_le_mul_right _ (Nat.factorial_pos m)
      _ = n.descFactorial m := h1
  exact h2.trans (Nat.descFactorial_le_pow n m)

/-- Product of `Nat.card` over coordinatewise predicates. -/
theorem card_pi_subtype {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (P : ∀ i, α i → Prop) :
    Nat.card {f : ∀ i, α i // ∀ i, P i (f i)} = ∏ i : ι, Nat.card {a : α i // P i a} := by
  open scoped Classical in
  have : ∀ i, Fintype (α i) := fun i => Fintype.ofFinite (α i)
  rw [Nat.card_congr (Equiv.subtypePiEquivPi (p := P)), Nat.card_eq_fintype_card, Fintype.card_pi]
  simp_rw [Nat.card_eq_fintype_card]

/-- Product of fractional upper bounds across independent coordinates. -/
theorem card_pi_subtype_le {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, Finite (α i)]
    (P : ∀ i, α i → Prop) {c d : ℕ}
    (h : ∀ i : ι, Nat.card {a : α i // P i a} * c ≤ d * Nat.card (α i)) :
    Nat.card {f : ∀ i, α i // ∀ i, P i (f i)} * c ^ (Fintype.card ι) ≤
      d ^ (Fintype.card ι) * Nat.card (∀ i, α i) := by
  open scoped Classical in
  have : ∀ i, Fintype (α i) := fun i => Fintype.ofFinite (α i)
  rw [card_pi_subtype, Nat.card_eq_fintype_card, Fintype.card_pi]
  simp_rw [← Nat.card_eq_fintype_card]
  have hprod : ∏ i : ι, (Nat.card {a : α i // P i a} * c) ≤
      ∏ i : ι, (d * Nat.card (α i)) :=
    Finset.prod_le_prod (fun i _ => h i)
  simpa [Finset.prod_mul_distrib, Finset.prod_const] using hprod

/-- Pure-`ℕ` union bound for `Nat.card`. -/
theorem card_exists_le_sum {ι Ω : Type*} [Fintype ι] [Finite Ω] (Bad : ι → Ω → Prop) :
    Nat.card {ω : Ω // ∃ i : ι, Bad i ω} ≤ ∑ i : ι, Nat.card {ω : Ω // Bad i ω} := by
  open scoped Classical in
  have : Fintype Ω := Fintype.ofFinite Ω
  let f : (Σ i : ι, {ω : Ω // Bad i ω}) → {ω : Ω // ∃ i : ι, Bad i ω} :=
    fun ⟨i, ⟨ω, h⟩⟩ => ⟨ω, i, h⟩
  have hf : Function.Surjective f := fun ⟨ω, i, h⟩ => ⟨⟨i, ⟨ω, h⟩⟩, rfl⟩
  calc Nat.card {ω : Ω // ∃ i : ι, Bad i ω}
      ≤ Nat.card (Σ i : ι, {ω : Ω // Bad i ω}) := Nat.card_le_card_of_surjective f hf
    _ = ∑ i : ι, Nat.card {ω : Ω // Bad i ω} := by
        rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
        simp_rw [Nat.card_eq_fintype_card]

/-- General pure-`ℕ` probabilistic existence via union bound. -/
theorem exists_not_bad_of_union_bound {ι Ω : Type*} [Fintype ι] [Finite Ω] [Nonempty Ω]
    (Bad : ι → Ω → Prop) {c d : ℕ}
    (hbad : ∀ i : ι, Nat.card {ω : Ω // Bad i ω} * c ≤ d * Nat.card Ω)
    (hstrict : Fintype.card ι * d < c) :
    ∃ ω : Ω, ∀ i : ι, ¬ Bad i ω := by
  have hΩpos : 0 < Nat.card Ω := Nat.card_pos
  have hmul : Nat.card {ω : Ω // ∃ i : ι, Bad i ω} * c < Nat.card Ω * c := by
    calc Nat.card {ω : Ω // ∃ i : ι, Bad i ω} * c
        ≤ (∑ i : ι, Nat.card {ω : Ω // Bad i ω}) * c :=
          Nat.mul_le_mul_right c (card_exists_le_sum Bad)
      _ = ∑ i : ι, (Nat.card {ω : Ω // Bad i ω} * c) := Finset.sum_mul _ _ _
      _ ≤ ∑ _i : ι, (d * Nat.card Ω) := Finset.sum_le_sum (fun i _ => hbad i)
      _ = (Fintype.card ι * d) * Nat.card Ω := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_assoc]
      _ < c * Nat.card Ω := Nat.mul_lt_mul_of_pos_right hstrict hΩpos
      _ = Nat.card Ω * c := mul_comm c _
  have hlt : Nat.card {ω : Ω // ∃ i : ι, Bad i ω} < Nat.card Ω :=
    Nat.lt_of_mul_lt_mul_right hmul
  by_contra hall
  push Not at hall
  have hsurj : Function.Surjective (Subtype.val : {ω : Ω // ∃ i : ι, Bad i ω} → Ω) :=
    fun ω => ⟨⟨ω, hall ω⟩, rfl⟩
  have hge : Nat.card Ω ≤ Nat.card {ω : Ω // ∃ i : ι, Bad i ω} :=
    Nat.card_le_card_of_surjective _ hsurj
  omega

/-- Restriction of a `ZMod 2`-linear map to a submodule is surjective. -/
theorem domRestrict_surjective {W V : Type*}
    [AddCommGroup W] [Module (ZMod 2) W]
    [AddCommGroup V] [Module (ZMod 2) V]
    (U : Submodule (ZMod 2) W) :
    Function.Surjective (fun φ : W →ₗ[ZMod 2] V => φ.domRestrict U) := by
  intro ψ
  obtain ⟨U', hcompl⟩ := Submodule.exists_isCompl U
  refine ⟨ψ.comp (U.projectionOnto U' hcompl), ?_⟩
  ext u
  change ψ ((U.projectionOnto U' hcompl) u.1) = ψ u
  rw [Submodule.projectionOnto_apply_left hcompl u]

/-- Coordinatewise product of surjective `ZMod 2`-linear maps indexed by a finset `I ⊆ α`
is surjective from `α → A` onto `∀ i : I, B i`. -/
def coordProductMap {α A : Type*} [DecidableEq α] [AddCommGroup A] [Module (ZMod 2) A]
    (I : Finset α) (B : I → Type*) [∀ i, AddCommGroup (B i)] [∀ i, Module (ZMod 2) (B i)]
    (π : ∀ i : I, A →ₗ[ZMod 2] B i) :
    (α → A) →ₗ[ZMod 2] (∀ i : I, B i) where
  toFun ω i := π i (ω i.1)
  map_add' ω₁ ω₂ := by ext i; simp
  map_smul' r ω := by ext i; simp

theorem coordProductMap_surjective {α A : Type*} [DecidableEq α] [AddCommGroup A]
    [Module (ZMod 2) A] (I : Finset α) (B : I → Type*)
    [∀ i, AddCommGroup (B i)] [∀ i, Module (ZMod 2) (B i)]
    (π : ∀ i : I, A →ₗ[ZMod 2] B i) (hπ : ∀ i : I, Function.Surjective (π i)) :
    Function.Surjective (coordProductMap I B π) := by
  intro target
  choose a ha using fun i : I => hπ i (target i)
  refine ⟨fun x => if hx : x ∈ I then a ⟨x, hx⟩ else 0, ?_⟩
  ext i
  simp [coordProductMap, i.2, ha i]

/-- Linear map `φ ↦ φ.domRestrict U`. -/
def domRestrictLinear {W V : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [AddCommGroup V] [Module (ZMod 2) V] (U : Submodule (ZMod 2) W) :
    (W →ₗ[ZMod 2] V) →ₗ[ZMod 2] (U →ₗ[ZMod 2] V) where
  toFun φ := φ.domRestrict U
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end CountingHelpers

/-! ### Step 1: Existence of a High-Rank First-Stage Hash `ω₁` -/

section Stage1

/-- Step 1: For every `k ≥ 1`, there exists `ω₁ : Ground k → Ground k → Ground k` such that
every `A₀` of size `baseSize k = 8 * k + 26` has a prefix element `z ∈ prefixSet A₀ hA₀` with
`rank (evalMap (tailSet A₀ hA₀) (Ground k) (ω₁ z)) ≥ 5 * k + 1`. -/
theorem exists_stage1 {k : ℕ} (hk : 1 ≤ k) :
    ∃ ω₁ : Ground k → Ground k → Ground k,
      ∀ (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k),
        ∃ z ∈ prefixSet A₀ hA₀,
          5 * k + 1 ≤
            Module.finrank (ZMod 2)
              (LinearMap.range (evalMap (tailSet A₀ hA₀) (Ground k) (ω₁ z))) := by
  let Ω₁ := Ground k → Ground k → Ground k
  let Idx := {A₀ : Finset (Ground k) // #A₀ = baseSize k}
  let Bad : Idx → Ω₁ → Prop := fun A ω₁ =>
    ∀ z ∈ prefixSet A.1 A.2,
      Module.finrank (ZMod 2)
        (LinearMap.range (evalMap (tailSet A.1 A.2) (Ground k) (ω₁ z))) ≤ 5 * k
  have hbad : ∀ A : Idx,
      Nat.card {ω₁ : Ω₁ // Bad A ω₁} * 2 ^ (72 * k ^ 2 + 384 * k) ≤
        2 ^ 16 * Nat.card Ω₁ := by
    intro A
    let T := tailSet A.1 A.2
    let P := prefixSet A.1 A.2
    let W := evenSubspace T
    let MapSpace := W →ₗ[ZMod 2] Ground k
    have : Finite MapSpace := finite_linearMap
    have hW : Module.finrank (ZMod 2) W = 8 * k + 16 := finrank_evenSubspace_tailSet A.1 A.2
    have hV : Module.finrank (ZMod 2) (Ground k) = 8 * k := finrank_ground hk
    -- Single-coordinate rank-deficiency bound via Lemma A5
    have hsingle : Nat.card {φ : MapSpace // Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 5 * k} *
        2 ^ (9 * k ^ 2 + 48 * k) ≤ 4 * Nat.card MapSpace := by
      have hA5 := card_linearMap_finrank_range_le (W := W) (V := Ground k) (r := 5 * k) (by omega)
      have hexp : (Module.finrank (ZMod 2) (Ground k) - 5 * k) *
          (Module.finrank (ZMod 2) W - 5 * k) = 9 * k ^ 2 + 48 * k := by
        rw [hV, hW]
        have h1 : 8 * k - 5 * k = 3 * k := by omega
        have h2 : 8 * k + 16 - 5 * k = 3 * k + 16 := by omega
        rw [h1, h2]
        ring
      rwa [hexp] at hA5
    -- Product over R = 8 prefix coordinates
    have hPcard : Fintype.card P = 8 := by
      rw [Fintype.card_coe, card_prefixSet]
      rfl
    have hprod := card_pi_subtype_le (ι := P) (α := fun _ => MapSpace)
      (P := fun _ φ => Module.finrank (ZMod 2) (LinearMap.range φ) ≤ 5 * k)
      (c := 2 ^ (9 * k ^ 2 + 48 * k)) (d := 4) (fun _ => hsingle)
    rw [hPcard] at hprod
    have hc_eq : (2 ^ (9 * k ^ 2 + 48 * k)) ^ 8 = 2 ^ (72 * k ^ 2 + 384 * k) := by
      rw [← pow_mul, show (9 * k ^ 2 + 48 * k) * 8 = 72 * k ^ 2 + 384 * k by ring]
    have hd_eq : (4 : ℕ) ^ 8 = 2 ^ 16 := by
      rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
    rw [hc_eq, hd_eq] at hprod
    -- Pull back along surjective coordinate product map proj₁
    let proj₁ : Ω₁ →ₗ[ZMod 2] (P → MapSpace) :=
      coordProductMap P (fun _ => MapSpace) (fun _ => evalMap T (Ground k))
    have hproj₁ : Function.Surjective proj₁ :=
      coordProductMap_surjective P (fun _ => MapSpace)
        (fun _ => evalMap T (Ground k)) (fun _ => evalMap_surjective T (Ground k))
    have hpull := card_preimage_le_of_surjective proj₁ hproj₁
      (fun f => ∀ z : P, Module.finrank (ZMod 2) (LinearMap.range (f z)) ≤ 5 * k) hprod
    have hcard_eq : Nat.card {ω₁ : Ω₁ // Bad A ω₁} =
        Nat.card {ω₁ : Ω₁ // ∀ z : P, Module.finrank (ZMod 2) (LinearMap.range (proj₁ ω₁ z)) ≤ 5 * k} := by
      refine Nat.card_congr
        { toFun := fun ⟨ω₁, h⟩ => ⟨ω₁, fun ⟨z, hz⟩ => h z hz⟩
          invFun := fun ⟨ω₁, h⟩ => ⟨ω₁, fun z hz => h ⟨z, hz⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rwa [hcard_eq]
  -- Count the number of index sets A₀ of size baseSize k
  have hIdx_card : Fintype.card Idx ≤ 2 ^ (64 * k ^ 2 + 208 * k) := by
    have heq : Fintype.card Idx = #(Finset.powersetCard (baseSize k) (Finset.univ : Finset (Ground k))) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨A₀, hA₀⟩ => ⟨A₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA₀⟩⟩
          invFun := fun ⟨A₀, hA₀⟩ => ⟨A₀, (Finset.mem_powersetCard.mp hA₀).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Finset.card_powersetCard, Finset.card_univ, card_ground hk]
    calc Nat.choose (2 ^ (8 * k)) (baseSize k)
        ≤ (2 ^ (8 * k)) ^ (baseSize k) := choose_le_pow_self _ _
      _ = 2 ^ (8 * k * baseSize k) := (pow_mul 2 _ _).symm
      _ = 2 ^ (64 * k ^ 2 + 208 * k) := by
          congr 1
          simp only [baseSize]
          ring
  have hstrict : Fintype.card Idx * 2 ^ 16 < 2 ^ (72 * k ^ 2 + 384 * k) := by
    calc Fintype.card Idx * 2 ^ 16
        ≤ 2 ^ (64 * k ^ 2 + 208 * k) * 2 ^ 16 := Nat.mul_le_mul_right _ hIdx_card
      _ = 2 ^ (64 * k ^ 2 + 208 * k + 16) := (pow_add 2 _ _).symm
      _ < 2 ^ (72 * k ^ 2 + 384 * k) := by
          apply Nat.pow_lt_pow_right (by omega)
          nlinarith
  obtain ⟨ω₁, hω₁⟩ := exists_not_bad_of_union_bound Bad hbad hstrict
  refine ⟨ω₁, fun A₀ hA₀ => ?_⟩
  have hnot := hω₁ ⟨A₀, hA₀⟩
  simp only [Bad] at hnot
  push Not at hnot
  obtain ⟨z, hz, hlt⟩ := hnot
  exact ⟨z, hz, by omega⟩

end Stage1

/-! ### Step 2: Existence of a Second-Stage Hash `ω₂` with Few Bad Slopes -/

section Stage2

/-- Surjectivity of `Φ₂ ↦ (psiMap Φ₂ c₂).domRestrict (KZeroInK Φ₁ c₁)` onto
`KZeroInK Φ₁ c₁ →ₗ[ZMod 2] GF k`. -/
private noncomputable def psiZeroMap {k : ℕ} {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (Φ₁ : W →ₗ[ZMod 2] Ground k) (c₁ c₂ : GF k) :
    (KSub Φ₁ c₁ →ₗ[ZMod 2] Ground k) →ₗ[ZMod 2] (KZeroInK Φ₁ c₁ →ₗ[ZMod 2] GF k) where
  toFun Φ₂ := (psiMap Φ₂ c₂).domRestrict (KZeroInK Φ₁ c₁)
  map_add' _ _ := by ext u; simp [psiMap]
  map_smul' _ _ := by ext u; simp [psiMap]

private theorem psiZeroMap_surjective {k : ℕ} {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    (Φ₁ : W →ₗ[ZMod 2] Ground k) (c₁ c₂ : GF k) :
    Function.Surjective (psiZeroMap Φ₁ c₁ c₂) := by
  intro ψ
  let lift : KZeroInK Φ₁ c₁ →ₗ[ZMod 2] Ground k :=
    (LinearMap.inl (ZMod 2) (GF k) (GF k)).comp ψ
  obtain ⟨Φ₂, hΦ₂⟩ := domRestrict_surjective (KZeroInK Φ₁ c₁) lift
  refine ⟨Φ₂, ?_⟩
  ext u
  have hu : Φ₂ u.1 = (ψ u, 0) := by
    have := LinearMap.congr_fun hΦ₂ u
    simpa [lift] using this
  simp [psiZeroMap, psiMap, hu, slopeDiff]

/-- Per-`c₁` counting bound on `EventA ∨ EventB` over `KSub Φ₁ c₁ →ₗ[ZMod 2] Ground k`. -/
private theorem card_eventA_or_eventB_le {k : ℕ} (hk : 1 ≤ k)
    {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Finite W]
    (hW : Module.finrank (ZMod 2) W = 8 * k + 16)
    (Φ₁ : W →ₗ[ZMod 2] Ground k)
    (hrank : 5 * k + 1 ≤ Module.finrank (ZMod 2) (LinearMap.range Φ₁))
    (c₁ : GF k) :
    Nat.card {Φ₂ : KSub Φ₁ c₁ →ₗ[ZMod 2] Ground k // EventA Φ₂ ∨ EventB Φ₁ c₁ Φ₂} *
      2 ^ (12 * k) ≤
      8 * Nat.card (KSub Φ₁ c₁ →ₗ[ZMod 2] Ground k) := by
  open scoped Classical in
  let Dom := KSub Φ₁ c₁ →ₗ[ZMod 2] Ground k
  have : Finite Dom := finite_linearMap
  have hdims := ratio_dim_bounds hk hW Φ₁ hrank c₁
  set t₁ := Module.finrank (ZMod 2) (KSub Φ₁ c₁)
  set t₀ := Module.finrank (ZMod 2) (KZero Φ₁)
  rcases hdims with ⟨ht₁, ht₀_le, hr₁_ge, hr₁_le, hdiff, ht₁_sub⟩
  -- Bound on EventA
  have hA : Nat.card {Φ₂ : Dom // EventA Φ₂} * 2 ^ (12 * k) ≤ 4 * Nat.card Dom := by
    have hA5 := card_linearMap_finrank_range_le (W := KSub Φ₁ c₁) (V := Ground k)
      (r := 4 * k) (by rw [finrank_ground hk]; omega)
    have hexp_ge : 12 * k ≤ (Module.finrank (ZMod 2) (Ground k) - 4 * k) * (t₁ - 4 * k) := by
      rw [finrank_ground hk]
      have h1 : 8 * k - 4 * k = 4 * k := by omega
      rw [h1]
      nlinarith
    calc Nat.card {Φ₂ : Dom // EventA Φ₂} * 2 ^ (12 * k)
        ≤ Nat.card {Φ₂ : Dom // EventA Φ₂} *
            2 ^ ((Module.finrank (ZMod 2) (Ground k) - 4 * k) * (t₁ - 4 * k)) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp_ge)
      _ ≤ 4 * Nat.card Dom := hA5
  -- Bound on EventB (union over c₂ : GF k)
  have hB : Nat.card {Φ₂ : Dom // EventB Φ₁ c₁ Φ₂} * 2 ^ (12 * k) ≤ 4 * Nat.card Dom := by
    let rB := 4 * k - (t₁ - t₀)
    have hrB_le : rB ≤ Module.finrank (ZMod 2) (GF k) := by
      rw [finrank_gf hk]
      omega
    have hsingleB : ∀ c₂ : GF k,
        Nat.card {Φ₂ : Dom //
          Module.finrank (ZMod 2) (LinearMap.range (psiZeroMap Φ₁ c₁ c₂ Φ₂)) ≤ rB} *
          2 ^ (16 * k) ≤ 4 * Nat.card Dom := by
      intro c₂
      have : Finite (KZeroInK Φ₁ c₁ →ₗ[ZMod 2] GF k) := finite_linearMap
      have hA5 := card_linearMap_finrank_range_le (W := KZeroInK Φ₁ c₁) (V := GF k)
        (r := rB) hrB_le
      have hexp_ge : 16 * k ≤
          (Module.finrank (ZMod 2) (GF k) - rB) *
          (Module.finrank (ZMod 2) (KZeroInK Φ₁ c₁) - rB) := by
        rw [finrank_gf hk, finrank_KZeroInK]
        have h1 : 4 * k - rB = t₁ - t₀ := by omega
        have h2 : t₀ - rB = t₁ - 4 * k := hdiff
        rw [h1, h2]
        nlinarith
      have hA5' : Nat.card {ψ : KZeroInK Φ₁ c₁ →ₗ[ZMod 2] GF k //
          Module.finrank (ZMod 2) (LinearMap.range ψ) ≤ rB} * 2 ^ (16 * k) ≤
          4 * Nat.card (KZeroInK Φ₁ c₁ →ₗ[ZMod 2] GF k) := by
        calc _ ≤ _ * 2 ^ ((Module.finrank (ZMod 2) (GF k) - rB) *
              (Module.finrank (ZMod 2) (KZeroInK Φ₁ c₁) - rB)) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hexp_ge)
          _ ≤ 4 * Nat.card (KZeroInK Φ₁ c₁ →ₗ[ZMod 2] GF k) := hA5
      exact card_preimage_le_of_surjective (psiZeroMap Φ₁ c₁ c₂)
        (psiZeroMap_surjective Φ₁ c₁ c₂)
        (fun ψ => Module.finrank (ZMod 2) (LinearMap.range ψ) ≤ rB) hA5'
    have hmul : Nat.card {Φ₂ : Dom // EventB Φ₁ c₁ Φ₂} * 2 ^ (12 * k) * 2 ^ (4 * k) ≤
        4 * Nat.card Dom * 2 ^ (4 * k) := by
      calc Nat.card {Φ₂ : Dom // EventB Φ₁ c₁ Φ₂} * 2 ^ (12 * k) * 2 ^ (4 * k)
          = Nat.card {Φ₂ : Dom // EventB Φ₁ c₁ Φ₂} * 2 ^ (16 * k) := by
            rw [mul_assoc, ← pow_add]
            congr 2
            omega
        _ ≤ (∑ c₂ : GF k, Nat.card {Φ₂ : Dom //
              Module.finrank (ZMod 2) (LinearMap.range (psiZeroMap Φ₁ c₁ c₂ Φ₂)) ≤ rB}) *
            2 ^ (16 * k) :=
            Nat.mul_le_mul_right _ (card_exists_le_sum _)
        _ = ∑ c₂ : GF k, (Nat.card {Φ₂ : Dom //
              Module.finrank (ZMod 2) (LinearMap.range (psiZeroMap Φ₁ c₁ c₂ Φ₂)) ≤ rB} *
            2 ^ (16 * k)) := Finset.sum_mul _ _ _
        _ ≤ ∑ _c₂ : GF k, (4 * Nat.card Dom) := Finset.sum_le_sum (fun c₂ _ => hsingleB c₂)
        _ = Fintype.card (GF k) * (4 * Nat.card Dom) := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ = 4 * Nat.card Dom * 2 ^ (4 * k) := by
            rw [card_gf hk]
            ring
    exact Nat.le_of_mul_le_mul_right hmul (by positivity)
  -- Union of EventA and EventB
  have hunion : Nat.card {Φ₂ : Dom // EventA Φ₂ ∨ EventB Φ₁ c₁ Φ₂} ≤
      Nat.card {Φ₂ : Dom // EventA Φ₂} + Nat.card {Φ₂ : Dom // EventB Φ₁ c₁ Φ₂} := by
    let f : ({Φ₂ : Dom // EventA Φ₂} ⊕ {Φ₂ : Dom // EventB Φ₁ c₁ Φ₂}) →
        {Φ₂ : Dom // EventA Φ₂ ∨ EventB Φ₁ c₁ Φ₂} :=
      Sum.elim (fun ⟨Φ₂, h⟩ => ⟨Φ₂, Or.inl h⟩) (fun ⟨Φ₂, h⟩ => ⟨Φ₂, Or.inr h⟩)
    have hf : Function.Surjective f := by
      rintro ⟨Φ₂, hA' | hB'⟩
      · exact ⟨Sum.inl ⟨Φ₂, hA'⟩, rfl⟩
      · exact ⟨Sum.inr ⟨Φ₂, hB'⟩, rfl⟩
    have hle := Nat.card_le_card_of_surjective f hf
    have hsum : Nat.card ({Φ₂ : Dom // EventA Φ₂} ⊕ {Φ₂ : Dom // EventB Φ₁ c₁ Φ₂}) =
        Nat.card {Φ₂ : Dom // EventA Φ₂} + Nat.card {Φ₂ : Dom // EventB Φ₁ c₁ Φ₂} := by
      have : Fintype Dom := Fintype.ofFinite Dom
      simp [Nat.card_eq_fintype_card]
    rwa [hsum] at hle
  calc Nat.card {Φ₂ : Dom // EventA Φ₂ ∨ EventB Φ₁ c₁ Φ₂} * 2 ^ (12 * k)
      ≤ (Nat.card {Φ₂ : Dom // EventA Φ₂} + Nat.card {Φ₂ : Dom // EventB Φ₁ c₁ Φ₂}) *
          2 ^ (12 * k) := Nat.mul_le_mul_right _ hunion
    _ = Nat.card {Φ₂ : Dom // EventA Φ₂} * 2 ^ (12 * k) +
        Nat.card {Φ₂ : Dom // EventB Φ₁ c₁ Φ₂} * 2 ^ (12 * k) := Nat.add_mul _ _ _
    _ ≤ 4 * Nat.card Dom + 4 * Nat.card Dom := Nat.add_le_add hA hB
    _ = 8 * Nat.card Dom := by ring

/-- Predicate asserting that slope `c₁` fails either `EventA` or `EventB` for `(A₀, z, ω₁, ω₂)`. -/
def IsBadSlope {k : ℕ}
    (ω₁ : Ground k → Ground k → Ground k) (ω₂ : GF k → Ground k → Ground k)
    (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k) (z : Ground k) (c₁ : GF k) : Prop :=
  let Φ₁ := evalMap (tailSet A₀ hA₀) (Ground k) (ω₁ z)
  let Φ₂ := (evalMap (tailSet A₀ hA₀) (Ground k) (ω₂ c₁)).domRestrict (KSub Φ₁ c₁)
  EventA Φ₂ ∨ EventB Φ₁ c₁ Φ₂

/-- Step 2: For `k ≥ 30` and any `(ω₁, zStar)` satisfying the rank guarantee of Step 1, there
exists `ω₂ : GF k → Ground k → Ground k` such that every `baseSize k`-subset `A₀` has fewer than
`badThresh k = 9 * k` bad slopes. -/
theorem exists_stage2 {k : ℕ} (hk : 30 ≤ k)
    (ω₁ : Ground k → Ground k → Ground k)
    (zStar : ∀ (A₀ : Finset (Ground k)), #A₀ = baseSize k → Ground k)
    (hzRank : ∀ (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k),
      5 * k + 1 ≤
        Module.finrank (ZMod 2)
          (LinearMap.range (evalMap (tailSet A₀ hA₀) (Ground k) (ω₁ (zStar A₀ hA₀))))) :
    ∃ ω₂ : GF k → Ground k → Ground k,
      ∀ (A₀ : Finset (Ground k)) (hA₀ : #A₀ = baseSize k),
        open scoped Classical in
        #(Finset.univ.filter (fun c₁ : GF k => IsBadSlope ω₁ ω₂ A₀ hA₀ (zStar A₀ hA₀) c₁)) <
          badThresh k := by
  open scoped Classical in
  have hk1 : 1 ≤ k := by omega
  let Ω₂ := GF k → Ground k → Ground k
  let BaseIdx := {A₀ : Finset (Ground k) // #A₀ = baseSize k}
  let SlopeIdx := {S : Finset (GF k) // #S = badThresh k}
  let Bad : (BaseIdx × SlopeIdx) → Ω₂ → Prop := fun ⟨A, S⟩ ω₂ =>
    ∀ c₁ ∈ S.1, IsBadSlope ω₁ ω₂ A.1 A.2 (zStar A.1 A.2) c₁
  have hbad : ∀ idx : BaseIdx × SlopeIdx,
      Nat.card {ω₂ : Ω₂ // Bad idx ω₂} * 2 ^ (108 * k ^ 2) ≤
        2 ^ (27 * k) * Nat.card Ω₂ := by
    rintro ⟨A, S⟩
    let T := tailSet A.1 A.2
    let z := zStar A.1 A.2
    let Φ₁ := evalMap T (Ground k) (ω₁ z)
    have hW : Module.finrank (ZMod 2) (evenSubspace T) = 8 * k + 16 :=
      finrank_evenSubspace_tailSet A.1 A.2
    have hrank : 5 * k + 1 ≤ Module.finrank (ZMod 2) (LinearMap.range Φ₁) := hzRank A.1 A.2
    let B : S.1 → Type := fun c₁ => KSub Φ₁ c₁.1 →ₗ[ZMod 2] Ground k
    have : ∀ c₁ : S.1, Finite (B c₁) := fun _ => finite_linearMap
    have hsingle : ∀ c₁ : S.1,
        Nat.card {Φ₂ : B c₁ // EventA Φ₂ ∨ EventB Φ₁ c₁.1 Φ₂} * 2 ^ (12 * k) ≤
          8 * Nat.card (B c₁) := fun c₁ =>
      card_eventA_or_eventB_le hk1 hW Φ₁ hrank c₁.1
    have hprod := card_pi_subtype_le (ι := S.1) (α := B)
      (P := fun c₁ Φ₂ => EventA Φ₂ ∨ EventB Φ₁ c₁.1 Φ₂)
      (c := 2 ^ (12 * k)) (d := 8) hsingle
    have hScard : Fintype.card S.1 = 9 * k := by
      rw [Fintype.card_coe, S.2]
      rfl
    rw [hScard] at hprod
    have hc_eq : (2 ^ (12 * k)) ^ (9 * k) = 2 ^ (108 * k ^ 2) := by
      rw [← pow_mul]
      congr 1
      ring
    have hd_eq : (8 : ℕ) ^ (9 * k) = 2 ^ (27 * k) := by
      have : (8 : ℕ) = 2 ^ 3 := by norm_num
      rw [this, ← pow_mul]
      congr 1
      ring
    rw [hc_eq, hd_eq] at hprod
    -- Surjective projection proj₂ : Ω₂ →ₗ (∀ c₁ : S.1, KSub Φ₁ c₁.1 →ₗ Ground k)
    let πc : ∀ c₁ : S.1, (Ground k → Ground k) →ₗ[ZMod 2] B c₁ := fun c₁ =>
      (domRestrictLinear (KSub Φ₁ c₁.1)).comp (evalMap T (Ground k))
    have hπc : ∀ c₁ : S.1, Function.Surjective (πc c₁) := fun c₁ =>
      (domRestrict_surjective (KSub Φ₁ c₁.1)).comp (evalMap_surjective T (Ground k))
    let proj₂ : Ω₂ →ₗ[ZMod 2] (∀ c₁ : S.1, B c₁) := coordProductMap S.1 B πc
    have hproj₂ : Function.Surjective proj₂ := coordProductMap_surjective S.1 B πc hπc
    have hpull := card_preimage_le_of_surjective proj₂ hproj₂
      (fun f => ∀ c₁ : S.1, EventA (f c₁) ∨ EventB Φ₁ c₁.1 (f c₁)) hprod
    have hcard_eq : Nat.card {ω₂ : Ω₂ // Bad (A, S) ω₂} =
        Nat.card {ω₂ : Ω₂ // ∀ c₁ : S.1, EventA (proj₂ ω₂ c₁) ∨ EventB Φ₁ c₁.1 (proj₂ ω₂ c₁)} := by
      refine Nat.card_congr
        { toFun := fun ⟨ω₂, h⟩ => ⟨ω₂, fun ⟨c₁, hc₁⟩ => h c₁ hc₁⟩
          invFun := fun ⟨ω₂, h⟩ => ⟨ω₂, fun c₁ hc₁ => h ⟨c₁, hc₁⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rwa [hcard_eq]
  -- Count index pairs (A₀, S)
  have hBase_card : Fintype.card BaseIdx ≤ 2 ^ (64 * k ^ 2 + 208 * k) := by
    have heq : Fintype.card BaseIdx =
        #(Finset.powersetCard (baseSize k) (Finset.univ : Finset (Ground k))) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨A₀, hA₀⟩ => ⟨A₀, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hA₀⟩⟩
          invFun := fun ⟨A₀, hA₀⟩ => ⟨A₀, (Finset.mem_powersetCard.mp hA₀).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Finset.card_powersetCard, Finset.card_univ, card_ground hk1]
    calc Nat.choose (2 ^ (8 * k)) (baseSize k)
        ≤ (2 ^ (8 * k)) ^ (baseSize k) := choose_le_pow_self _ _
      _ = 2 ^ (8 * k * baseSize k) := (pow_mul 2 _ _).symm
      _ = 2 ^ (64 * k ^ 2 + 208 * k) := by congr 1; simp only [baseSize]; ring
  have hSlope_card : Fintype.card SlopeIdx ≤ 2 ^ (36 * k ^ 2) := by
    have heq : Fintype.card SlopeIdx =
        #(Finset.powersetCard (badThresh k) (Finset.univ : Finset (GF k))) := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨S, hS⟩ => ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩
          invFun := fun ⟨S, hS⟩ => ⟨S, (Finset.mem_powersetCard.mp hS).2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [heq, Finset.card_powersetCard, Finset.card_univ, card_gf hk1]
    calc Nat.choose (2 ^ (4 * k)) (badThresh k)
        ≤ (2 ^ (4 * k)) ^ (badThresh k) := choose_le_pow_self _ _
      _ = 2 ^ (4 * k * badThresh k) := (pow_mul 2 _ _).symm
      _ = 2 ^ (36 * k ^ 2) := by congr 1; simp only [badThresh]; ring
  have hstrict : Fintype.card (BaseIdx × SlopeIdx) * 2 ^ (27 * k) < 2 ^ (108 * k ^ 2) := by
    rw [Fintype.card_prod]
    calc Fintype.card BaseIdx * Fintype.card SlopeIdx * 2 ^ (27 * k)
        ≤ 2 ^ (64 * k ^ 2 + 208 * k) * 2 ^ (36 * k ^ 2) * 2 ^ (27 * k) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hBase_card hSlope_card)
      _ = 2 ^ (100 * k ^ 2 + 235 * k) := by
          rw [← pow_add, ← pow_add]
          congr 1
          ring
      _ < 2 ^ (108 * k ^ 2) := by
          apply Nat.pow_lt_pow_right (by omega)
          nlinarith
  obtain ⟨ω₂, hω₂⟩ := exists_not_bad_of_union_bound Bad hbad hstrict
  refine ⟨ω₂, fun A₀ hA₀ => ?_⟩
  by_contra hge
  push Not at hge
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hge
  have hbadS : Bad (⟨A₀, hA₀⟩, ⟨S, hScard⟩) ω₂ := fun c₁ hc₁ =>
    (Finset.mem_filter.mp (hSsub hc₁)).2
  exact hω₂ (⟨A₀, hA₀⟩, ⟨S, hScard⟩) hbadS

end Stage2

/-! ### Base Coloring and Missing-Color Bound -/

section BaseColor

/-- Base coloring `f₀` on subsets `S` of `Ground k`:
* for odd `#S`: `ratioColor ω₁ ω₂ (min S) (S \ {min S})`;
* for even `#S ≥ 2`: `Prod.swap (ratioColor ω₁ ω₂ (min S) (S \ {min S, min₂ S}))`;
* for `S = ∅`: `(0, 0)`. -/
noncomputable def baseColor {k : ℕ}
    (ω₁ : Ground k → Ground k → Ground k)
    (ω₂ : GF k → Ground k → Ground k)
    (S : Finset (Ground k)) : Ground k :=
  if hodd : Odd #S then
    have hSne : S.Nonempty := by
      rw [← Finset.card_pos]
      obtain ⟨m, hm⟩ := hodd
      omega
    let z := S.min' hSne
    ratioColor ω₁ ω₂ z (S.erase z)
  else if hge2 : 2 ≤ #S then
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let z₁ := S.min' hSne
    have hS'ne : (S.erase z₁).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.min'_mem S hSne)]
      omega
    let z₂ := (S.erase z₁).min' hS'ne
    Prod.swap (ratioColor ω₁ ω₂ z₁ ((S.erase z₁).erase z₂))
  else (0, 0)

theorem baseColor_of_odd {k : ℕ}
    (ω₁ : Ground k → Ground k → Ground k) (ω₂ : GF k → Ground k → Ground k)
    {S : Finset (Ground k)} (hodd : Odd #S) {hSne : S.Nonempty} {z : Ground k}
    (hmin : S.min' hSne = z) :
    baseColor ω₁ ω₂ S = ratioColor ω₁ ω₂ z (S.erase z) := by
  simp only [baseColor, hodd, ↓reduceDIte]
  have : S.min' (by rw [← Finset.card_pos]; obtain ⟨m, hm⟩ := hodd; omega) = z := hmin
  simp [this]

theorem baseColor_of_even {k : ℕ}
    (ω₁ : Ground k → Ground k → Ground k) (ω₂ : GF k → Ground k → Ground k)
    {S : Finset (Ground k)} (hnotOdd : ¬ Odd #S) (hge2 : 2 ≤ #S)
    {hSne : S.Nonempty} {z₁ : Ground k} (hmin1 : S.min' hSne = z₁)
    {hS'ne : (S.erase z₁).Nonempty} {z₂ : Ground k} (hmin2 : (S.erase z₁).min' hS'ne = z₂) :
    baseColor ω₁ ω₂ S = Prod.swap (ratioColor ω₁ ω₂ z₁ ((S.erase z₁).erase z₂)) := by
  simp only [baseColor, hnotOdd, hge2, ↓reduceDIte]
  have h1 : S.min' (Finset.card_pos.mp (by omega)) = z₁ := hmin1
  simp only [h1]
  have h2 : (S.erase z₁).min' (by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (h1 ▸ Finset.min'_mem S _)]; omega) = z₂ :=
    hmin2
  simp only [h2]

/-- Combined Steps 1 + 2: for every `k ≥ 30`, there exists a base coloring
`f₀ : Finset (Ground k) → Ground k` such that every subset `A₀` of size `baseSize k = 8 * k + 26`
misses at most `repairBound k = 81 * k ^ 2` colors among its strict subsets of size `< baseSize k`. -/
theorem exists_base_coloring {k : ℕ} (hk : 30 ≤ k) :
    ∃ f₀ : Finset (Ground k) → Ground k,
      ∀ (A₀ : Finset (Ground k)), #A₀ = baseSize k →
        #(Finset.univ \ (A₀.powerset.filter (fun S => #S < baseSize k)).image f₀) ≤
          repairBound k := by
  open scoped Classical in
  have hk1 : 1 ≤ k := by omega
  obtain ⟨ω₁, hω₁⟩ := exists_stage1 hk1
  choose zStar hzMem hzRank using hω₁
  obtain ⟨ω₂, hω₂⟩ := exists_stage2 hk ω₁ zStar hzRank
  refine ⟨baseColor ω₁ ω₂, fun A₀ hA₀ => ?_⟩
  let B₁ : Finset (GF k) :=
    Finset.univ.filter (fun c₁ : GF k => IsBadSlope ω₁ ω₂ A₀ hA₀ (zStar A₀ hA₀) c₁)
  have hB₁_card : #B₁ < badThresh k := hω₂ A₀ hA₀
  let Covered := (A₀.powerset.filter (fun S => #S < baseSize k)).image (baseColor ω₁ ω₂)
  let Missing := Finset.univ \ Covered
  -- Every missing color (x, y) must have BOTH x ∈ B₁ and y ∈ B₁
  have hsub : Missing ⊆ B₁ ×ˢ B₁ := by
    intro p hp
    rcases p with ⟨x, y⟩
    have hnotCov : (x, y) ∉ Covered := (Finset.mem_sdiff.mp hp).2
    rw [Finset.mem_product]
    constructor
    · -- Show x ∈ B₁ (else odd subset covers (x, y))
      by_contra hx
      have hxGood : ¬ IsBadSlope ω₁ ω₂ A₀ hA₀ (zStar A₀ hA₀) x := by
        intro hbad
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hbad⟩)
      simp only [IsBadSlope, not_or] at hxGood
      obtain ⟨B, hBsub, hBeven, hBcolor⟩ := exists_evenSupp_ratioColor_eq hk1
        (tailSet A₀ hA₀) (card_tailSet A₀ hA₀) ω₁ ω₂ (zStar A₀ hA₀) x
        (hzRank A₀ hA₀) hxGood.1 hxGood.2 y
      have hodd := oddSubset_props A₀ hA₀ (hzMem A₀ hA₀) hBsub hBeven
      rcases hodd with ⟨hSsub, hSlt, hSodd, hSne, hmin, herase⟩
      let S := insert (zStar A₀ hA₀) B
      have hfS : baseColor ω₁ ω₂ S = (x, y) := by
        rw [baseColor_of_odd ω₁ ω₂ hSodd hmin, herase, hBcolor]
      apply hnotCov
      refine Finset.mem_image.mpr ⟨S, ?_, hfS⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSsub, hSlt⟩
    · -- Show y ∈ B₁ (else even subset covers (x, y))
      by_contra hy
      have hyGood : ¬ IsBadSlope ω₁ ω₂ A₀ hA₀ (zStar A₀ hA₀) y := by
        intro hbad
        exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hbad⟩)
      simp only [IsBadSlope, not_or] at hyGood
      obtain ⟨B, hBsub, hBeven, hBcolor⟩ := exists_evenSupp_ratioColor_eq hk1
        (tailSet A₀ hA₀) (card_tailSet A₀ hA₀) ω₁ ω₂ (zStar A₀ hA₀) y
        (hzRank A₀ hA₀) hyGood.1 hyGood.2 x
      have heven := evenSubset_props A₀ hA₀ (hzMem A₀ hA₀) hBsub hBeven
      rcases heven with ⟨hSsub, hSlt, hSnotOdd, hSge2, hSne, hmin1, hS'ne, hmin2, herase2⟩
      let S := insert (zStar A₀ hA₀) (insert (separator A₀ hA₀) B)
      have hfS : baseColor ω₁ ω₂ S = (x, y) := by
        rw [baseColor_of_even ω₁ ω₂ hSnotOdd hSge2 hmin1 hmin2, herase2, hBcolor]
        rfl
      apply hnotCov
      refine Finset.mem_image.mpr ⟨S, ?_, hfS⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSsub, hSlt⟩
  calc #Missing
      ≤ #(B₁ ×ˢ B₁) := Finset.card_le_card hsub
    _ = #B₁ * #B₁ := Finset.card_product B₁ B₁
    _ ≤ badThresh k * badThresh k := Nat.mul_le_mul hB₁_card.le hB₁_card.le
    _ = repairBound k := by simp only [badThresh, repairBound]; ring

end BaseColor

end Erdos624
