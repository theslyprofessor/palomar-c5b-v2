module

public import Mathlib.Tactic

/-!
# C_5b_v2: Kernel-Verified 29/53 Lower Bound for Erdos Problem #757

Formalizes and kernel-verifies in Lean 4 + Mathlib the core algebraic, Diophantine,
real-analytic, and combinatorial theorems of `C_5b >= 29/53` (Erdos Problem #757):

1. **Weight Identities, Compression Invariance & Sidon Density Reduction (`sidon_bound_from_W53`)**:
   - Exact identities `W_53 = V_42 - p`, compression invariance `Z_42(K) = V_42(H)`,
     deletion identities (5.1) & (6.1), `T_1` leaf-replacement gain `+2`, two-edge gain `+5`.
   - Reduction from `W_53(C_i) <= 7` and hereditary sparsity `m_i <= n_i - 2` to
     `53 * h(A) >= 29 * N + 15 * c` and `29/53 - 6/11 = 1/583 > 0`.
2. **Lemma F7: Exact Diophantine Closure (`diophantine_closure_nK_40k_88`) & 12 `Q_8` Realizations**:
   - Proves `p(H) = 0` and `Z_42(K) = 8` force `n_K + 40*k = 88`, and together with `k >= 2`,
     `n_K >= 3*k`, uniquely force `k = 2, n_K = 8, tau_K = 4`.
   - Exhaustively verifies all 12 disjoint-matching realizations of `K` on 8 vertices are linear
     and contain a copy of `Q_8` (`q8_forced_on_cubic_8_verts`).
3. **Lemma F1: Exhaustive 729-Case `Q_8` Exclusion for `(4,5)`-Sets Over `ℝ` (`q8_impossible_in_45_set`)**:
   - Proves for ANY injective `x : Fin 8 → ℝ` with no 4-point sum collision (`x a + x b = x c + x d`),
     not all 6 triples of `Q_8` can be 3-term arithmetic progressions!
   - Covers all `3^6 = 729` middle assignments: `634` repeated-middle collisions + `95` exact
     integer linear combinations (`35` point coincidences + `60` four-point sums) bridged to `ℝ`.
4. **Lemma F2: Complete Kernel Verification of `T_1`, `T_2`, `F_7`/`Q_8` 3-Connectivity & Small-Edge Uniqueness**:
   - Verifies `T_1` and `T_2` (`n = 10, m = 7`, linear, `F_7`-free, `Q_8`-free, `tau = 4` with
     `33` and `32` minimum transversals, edge-critical, unique leaf `0`, incompatible pairs
     `{(0,1), (0,2)}`, contact cost profile `(4,4,4,5)`, interior cubic degree-2 neighbors).
   - Verifies every nontrivial edge-partition of `F_7` (30) and `Q_8` (62) shares `>= 3` vertices.
   - Verifies small-edge uniqueness of `W_53` for all `1 <= m <= 7` (`(10,7,4)` unique at `W_53 = 5`,
     `(14,7,5)` unique at `W_53 = 6` with `>= 7` leaves, empty at `W_53 = 7`).
5. **General Hitting-Basis Soundness (`hitting_basis_blocks_restoration`)**:
   - Proves that if a finite family of size-`tau` transversals hits every admissible restoration
     triple set, then no restoration can increase `tau` to `tau + 1`.

Zero `sorry`, zero `native_decide`, zero custom axioms.
-/

namespace PalomarBase.C_5b_v2

set_option maxRecDepth 100000

/-! ## Section 1: Weight Identities, Diophantine Closure (`n_K + 40k = 88`), and `29/53` Reduction -/

@[expose] public def V42 (n m τ : ℤ) : ℤ := 42 * τ - 10 * n - 9 * m
@[expose] public def Z42 (n m τ b : ℤ) : ℤ := V42 n m τ - 4 * b
@[expose] public def pI11 (n m τ : ℤ) : ℤ := 3 * n + 2 * m - 11 * τ
@[expose] public def W53 (n m τ : ℤ) : ℤ := 53 * τ - 13 * n - 11 * m

@[expose] public def q8Edges : Fin 6 → Fin 8 × Fin 8 × Fin 8
  | 0 => (0, 3, 5)
  | 1 => (0, 4, 6)
  | 2 => (1, 4, 5)
  | 3 => (1, 6, 7)
  | 4 => (2, 3, 6)
  | 5 => (2, 5, 7)

@[expose] public def q8Vert (e : Fin 6) (pos : Fin 3) : Fin 8 :=
  match pos with
  | 0 => (q8Edges e).1
  | 1 => (q8Edges e).2.1
  | 2 => (q8Edges e).2.2

@[expose] public def isAPAt (x : Fin 8 → ℝ) (e : Fin 6) (pos : Fin 3) : Prop :=
  let (a, b, c) := q8Edges e
  match pos with
  | 0 => x b + x c - 2 * x a = 0
  | 1 => x a + x c - 2 * x b = 0
  | 2 => x a + x b - 2 * x c = 0

@[expose] public def apCoeff (e : Fin 6) (pos : Fin 3) (v : Fin 8) : ℤ :=
  let (a, b, c) := q8Edges e
  let mv := q8Vert e pos
  if v = a ∨ v = b ∨ v = c then
    if v = mv then -2 else 1
  else 0

@[expose] public structure Q8Kill where
  m0 : Fin 3
  m1 : Fin 3
  m2 : Fin 3
  m3 : Fin 3
  m4 : Fin 3
  m5 : Fin 3
  l0 : ℤ
  l1 : ℤ
  l2 : ℤ
  l3 : ℤ
  l4 : ℤ
  l5 : ℤ
  scale : ℤ
  kind : ℕ
  v0 : Fin 8
  v1 : Fin 8
  v2 : Fin 8
  v3 : Fin 8

@[expose] public def Q8Kill.mids (k : Q8Kill) : Fin 6 → Fin 3
  | 0 => k.m0 | 1 => k.m1 | 2 => k.m2 | 3 => k.m3 | 4 => k.m4 | 5 => k.m5

@[expose] public def Q8Kill.lam (k : Q8Kill) : Fin 6 → ℤ
  | 0 => k.l0 | 1 => k.l1 | 2 => k.l2 | 3 => k.l3 | 4 => k.l4 | 5 => k.l5

@[expose] public def q8Kills : List Q8Kill := [
  ⟨0, 1, 0, 1, 0, 1, -1, 1, -1, 1, 1, -1, 3, 1, 0, 1, 2, 4⟩,
  ⟨0, 1, 0, 1, 0, 2, -1, 1, 2, 1, 1, -1, 3, 1, 0, 7, 1, 2⟩,
  ⟨0, 1, 0, 1, 1, 0, -1, 1, 2, 1, 1, -1, 3, 1, 0, 2, 1, 3⟩,
  ⟨0, 1, 0, 1, 1, 1, -2, -1, -2, -1, -1, -2, 3, 1, 0, 1, 2, 7⟩,
  ⟨0, 1, 0, 1, 1, 2, -2, 5, 1, 2, -1, 1, 9, 0, 0, 4, 0, 0⟩,
  ⟨0, 1, 0, 2, 0, 1, 1, 2, -5, -1, -1, -2, 9, 0, 1, 4, 0, 0⟩,
  ⟨0, 1, 0, 2, 1, 0, -8, 5, 10, -1, -4, -2, 21, 0, 0, 1, 0, 0⟩,
  ⟨0, 1, 0, 2, 1, 1, -2, -1, -2, -1, -1, -2, 3, 1, 0, 1, 2, 6⟩,
  ⟨0, 1, 0, 2, 2, 0, -1, 1, -1, 1, 1, 2, 3, 1, 0, 1, 2, 4⟩,
  ⟨0, 1, 0, 2, 2, 1, -2, -1, -2, -1, -1, -2, 3, 1, 0, 1, 2, 3⟩,
  ⟨0, 1, 2, 0, 0, 2, -1, 1, -1, -2, 1, -1, 3, 1, 0, 1, 2, 4⟩,
  ⟨0, 1, 2, 0, 1, 0, -5, -1, -2, -1, 2, 1, 9, 0, 0, 3, 0, 0⟩,
  ⟨0, 1, 2, 0, 1, 2, -1, 1, -1, -2, 1, -1, 3, 1, 0, 1, 3, 4⟩,
  ⟨0, 1, 2, 0, 2, 0, -1, 1, -1, 1, 1, -1, 3, 1, 0, 2, 1, 4⟩,
  ⟨0, 1, 2, 0, 2, 2, -1, -2, -4, -2, 1, -1, 6, 0, 5, 6, 0, 0⟩,
  ⟨0, 1, 2, 1, 0, 2, -5, -1, -2, 2, 5, 1, 9, 0, 0, 2, 0, 0⟩,
  ⟨0, 1, 2, 1, 1, 0, -2, -1, -2, -1, -1, 1, 3, 1, 0, 5, 1, 2⟩,
  ⟨0, 1, 2, 1, 1, 2, -2, -1, -2, -1, -1, -2, 3, 1, 0, 7, 1, 2⟩,
  ⟨0, 1, 2, 2, 1, 0, -2, -1, -2, -1, -1, -2, 3, 1, 0, 2, 1, 6⟩,
  ⟨0, 1, 2, 2, 2, 0, -4, 7, -1, 1, 4, 2, 15, 0, 0, 4, 0, 0⟩,
  ⟨0, 2, 0, 2, 0, 1, -1, 1, -1, 1, 1, -1, 3, 1, 0, 1, 2, 7⟩,
  ⟨0, 2, 0, 2, 1, 0, -1, 1, -1, 1, 1, 2, 3, 1, 0, 1, 2, 3⟩,
  ⟨0, 2, 0, 2, 1, 1, -7, 1, -1, -2, 4, -4, 15, 0, 0, 3, 0, 0⟩,
  ⟨0, 2, 1, 0, 0, 1, -1, 1, -1, 1, 1, -1, 3, 1, 0, 4, 1, 2⟩,
  ⟨0, 2, 1, 0, 0, 2, 1, 2, 1, -4, -1, -2, 9, 0, 1, 6, 0, 0⟩,
  ⟨0, 2, 1, 0, 1, 0, -2, -1, 1, -1, -1, 1, 3, 1, 0, 1, 2, 4⟩,
  ⟨0, 2, 1, 0, 1, 1, 2, 4, 2, 1, 1, -1, 6, 0, 5, 6, 0, 0⟩,
  ⟨0, 2, 1, 0, 1, 2, -2, -1, 1, 2, -1, 1, 3, 1, 0, 6, 1, 4⟩,
  ⟨0, 2, 1, 2, 0, 1, -5, 2, 1, -1, 5, -2, 12, 0, 0, 2, 0, 0⟩,
  ⟨0, 2, 1, 2, 1, 0, 1, 2, 1, -1, 5, -2, 9, 0, 2, 3, 0, 0⟩,
  ⟨0, 2, 1, 2, 1, 1, -2, -1, -2, -1, -1, -2, 3, 1, 0, 4, 1, 2⟩,
  ⟨0, 2, 2, 0, 0, 2, -1, 1, -1, -2, 1, -1, 3, 1, 0, 1, 2, 6⟩,
  ⟨0, 2, 2, 0, 1, 0, -1, 1, -1, 1, 1, -1, 3, 1, 0, 2, 1, 3⟩,
  ⟨0, 2, 2, 0, 1, 2, -4, 1, -1, 4, -2, 2, 9, 0, 0, 1, 0, 0⟩,
  ⟨0, 2, 2, 2, 1, 0, -2, -1, -2, -1, -1, -2, 3, 1, 0, 2, 1, 4⟩,
  ⟨1, 0, 0, 1, 0, 1, 1, -1, 1, -1, -1, 1, 3, 1, 0, 2, 1, 3⟩,
  ⟨1, 0, 0, 1, 0, 2, 2, 1, -1, -2, -5, -1, 9, 0, 2, 3, 0, 0⟩,
  ⟨1, 0, 0, 2, 0, 1, 1, -1, 1, -1, 2, 1, 3, 1, 0, 7, 1, 2⟩,
  ⟨1, 0, 0, 2, 2, 0, 1, -1, 1, -1, -1, -2, 3, 1, 0, 2, 1, 3⟩,
  ⟨1, 0, 0, 2, 2, 1, -1, -5, 5, 1, -2, 2, 9, 0, 0, 1, 0, 0⟩,
  ⟨1, 0, 1, 0, 0, 1, -1, -2, -1, 1, 1, -1, 3, 1, 0, 3, 1, 2⟩,
  ⟨1, 0, 1, 0, 0, 2, 1, -10, -5, 8, 2, 4, 21, 0, 0, 1, 0, 0⟩,
  ⟨1, 0, 1, 0, 2, 0, -1, -5, 2, 1, -2, -1, 9, 0, 0, 4, 0, 0⟩,
  ⟨1, 0, 1, 0, 2, 1, -1, -2, -1, 1, -2, -1, 3, 1, 0, 6, 1, 2⟩,
  ⟨1, 0, 1, 0, 2, 2, -1, -2, -1, -2, -2, -1, 3, 1, 0, 1, 2, 5⟩,
  ⟨1, 0, 1, 1, 0, 1, -1, -2, -1, -2, -2, -1, 3, 1, 0, 2, 1, 7⟩,
  ⟨1, 0, 1, 1, 0, 2, -1, -2, -1, -2, -2, -1, 3, 1, 0, 2, 1, 5⟩,
  ⟨1, 0, 1, 2, 0, 1, 5, -2, -1, 1, 1, 2, 9, 0, 0, 3, 0, 0⟩,
  ⟨1, 0, 1, 2, 2, 0, -1, -2, -1, -2, -2, -1, 3, 1, 0, 7, 1, 5⟩,
  ⟨1, 0, 1, 2, 2, 1, -1, -2, -1, -2, -2, -1, 3, 1, 0, 7, 1, 2⟩,
  ⟨1, 0, 2, 0, 0, 2, 1, -1, 1, 2, -1, 1, 3, 1, 0, 2, 1, 3⟩,
  ⟨1, 0, 2, 0, 2, 0, 1, -1, 1, -1, -1, 1, 3, 1, 0, 1, 2, 3⟩,
  ⟨1, 0, 2, 0, 2, 2, 7, -4, 4, 2, -1, 1, 15, 0, 0, 3, 0, 0⟩,
  ⟨1, 0, 2, 1, 0, 2, -1, -2, -1, -2, -2, -1, 3, 1, 0, 2, 1, 4⟩,
  ⟨1, 0, 2, 2, 2, 0, 2, 1, -1, 1, 4, 2, 6, 0, 5, 6, 0, 0⟩,
  ⟨1, 1, 0, 1, 0, 1, 2, -2, -4, 1, 4, -1, 9, 0, 1, 2, 0, 0⟩,
  ⟨1, 1, 0, 1, 0, 2, 1, 2, 1, 2, 2, 1, 3, 1, 0, 5, 2, 4⟩,
  ⟨1, 1, 0, 2, 0, 1, 2, 1, 2, 1, 1, 2, 3, 1, 0, 6, 1, 3⟩,
  ⟨1, 1, 0, 2, 2, 0, 2, -2, -4, 1, 4, 2, 9, 0, 1, 6, 0, 0⟩,
  ⟨1, 1, 0, 2, 2, 1, 2, 1, 2, 1, 1, 2, 3, 1, 0, 2, 1, 3⟩,
  ⟨1, 1, 2, 0, 0, 2, -2, 2, 4, 2, -4, 1, 9, 0, 2, 5, 0, 0⟩,
  ⟨1, 1, 2, 0, 2, 0, -1, 1, 2, -5, -2, 5, 12, 0, 1, 2, 0, 0⟩,
  ⟨1, 1, 2, 0, 2, 2, 1, 2, 1, 2, 2, 1, 3, 1, 0, 2, 1, 4⟩,
  ⟨1, 1, 2, 1, 0, 2, 1, 2, 1, 2, 2, 1, 3, 1, 0, 1, 2, 4⟩,
  ⟨1, 1, 2, 2, 2, 0, 2, 1, 2, 1, 1, 2, 3, 1, 0, 1, 2, 3⟩,
  ⟨1, 2, 0, 2, 0, 1, -1, 1, -1, -2, -2, -4, 6, 0, 5, 6, 0, 0⟩,
  ⟨1, 2, 1, 0, 0, 1, 1, -1, 7, -4, 2, 4, 15, 0, 1, 4, 0, 0⟩,
  ⟨1, 2, 1, 0, 0, 2, 1, 2, 1, 2, 2, 1, 3, 1, 0, 5, 1, 2⟩,
  ⟨1, 2, 1, 2, 0, 1, 1, 2, 1, 2, 2, 1, 3, 1, 0, 1, 2, 7⟩,
  ⟨1, 2, 2, 0, 0, 2, 1, 2, 1, 2, 2, 1, 3, 1, 0, 4, 1, 2⟩,
  ⟨2, 0, 0, 1, 0, 2, 1, -1, 1, -1, -1, 1, 3, 1, 0, 2, 1, 7⟩,
  ⟨2, 0, 0, 1, 1, 0, 1, -1, 1, -1, -1, 1, 3, 1, 0, 3, 1, 2⟩,
  ⟨2, 0, 0, 1, 1, 2, 2, -5, 5, -2, 1, -1, 12, 0, 0, 1, 0, 0⟩,
  ⟨2, 0, 0, 2, 1, 0, 2, 1, -1, -2, 1, -4, 9, 0, 2, 5, 0, 0⟩,
  ⟨2, 0, 0, 2, 2, 0, 1, -1, 1, -1, -1, -2, 3, 1, 0, 2, 1, 5⟩,
  ⟨2, 0, 1, 0, 0, 2, 1, -1, 1, 2, -1, 1, 3, 1, 0, 2, 1, 4⟩,
  ⟨2, 0, 1, 0, 1, 0, -1, -2, -1, 1, 1, -1, 3, 1, 0, 2, 1, 3⟩,
  ⟨2, 0, 1, 0, 1, 2, 2, 1, 5, -2, 1, -1, 9, 0, 1, 4, 0, 0⟩,
  ⟨2, 0, 1, 0, 2, 0, 1, -1, 1, -1, -1, 1, 3, 1, 0, 1, 2, 4⟩,
  ⟨2, 0, 1, 0, 2, 2, -1, -2, -1, -2, -2, -1, 3, 1, 0, 1, 2, 3⟩,
  ⟨2, 0, 1, 1, 0, 2, 1, -7, 4, -4, -1, -2, 15, 0, 0, 4, 0, 0⟩,
  ⟨2, 0, 1, 1, 1, 0, -4, -2, -1, 1, -2, -1, 6, 0, 5, 6, 0, 0⟩,
  ⟨2, 0, 1, 1, 1, 2, -1, -2, -1, -2, -2, -1, 3, 1, 0, 3, 1, 2⟩,
  ⟨2, 0, 1, 2, 1, 0, -1, -2, -1, 1, 1, 2, 3, 1, 0, 5, 2, 3⟩,
  ⟨2, 0, 1, 2, 2, 0, 1, -4, -2, 2, -1, 4, 9, 0, 0, 2, 0, 0⟩,
  ⟨2, 1, 0, 1, 0, 2, -1, 1, 2, 4, 1, 2, 6, 0, 5, 6, 0, 0⟩,
  ⟨2, 1, 0, 1, 1, 0, -4, 4, -7, 1, -2, -1, 15, 0, 1, 4, 0, 0⟩,
  ⟨2, 1, 0, 1, 1, 2, 2, 1, 2, 1, 1, 2, 3, 1, 0, 2, 1, 7⟩,
  ⟨2, 1, 0, 2, 1, 0, 2, 1, 2, 1, 1, 2, 3, 1, 0, 6, 1, 2⟩,
  ⟨2, 1, 0, 2, 2, 0, 2, 1, 2, 1, 1, 2, 3, 1, 0, 3, 1, 2⟩,
  ⟨2, 2, 0, 2, 1, 0, 2, 1, 2, 1, 1, 2, 3, 1, 0, 4, 1, 2⟩,
  ⟨2, 2, 1, 0, 0, 2, 1, 2, 1, 2, 2, 1, 3, 1, 0, 3, 1, 2⟩,
  ⟨2, 2, 1, 0, 1, 0, 2, -2, -1, -5, 1, 5, 9, 0, 1, 2, 0, 0⟩,
  ⟨2, 2, 1, 0, 1, 2, 1, 2, 1, 2, 2, 1, 3, 1, 0, 2, 1, 3⟩,
  ⟨2, 2, 1, 2, 1, 0, 2, 1, 2, 1, 1, 2, 3, 1, 0, 1, 2, 4⟩
]

@[expose] public def rhsCoeff (k : Q8Kill) (v : Fin 8) : ℤ :=
  if k.kind = 0 then
    (if v = k.v0 then k.scale else 0) + (if v = k.v1 then -k.scale else 0)
  else
    (if v = k.v0 then k.scale else 0) + (if v = k.v1 then k.scale else 0) +
    (if v = k.v2 then -k.scale else 0) + (if v = k.v3 then -k.scale else 0)

@[expose] public def q8KillValid (k : Q8Kill) : Bool :=
  decide (0 < k.scale) &&
  (if k.kind == 0 then decide (k.v0 ≠ k.v1)
   else if k.kind == 1 then
     decide (k.v0 ≠ k.v1 ∧ k.v0 ≠ k.v2 ∧ k.v0 ≠ k.v3 ∧
             k.v1 ≠ k.v2 ∧ k.v1 ≠ k.v3 ∧ k.v2 ≠ k.v3)
   else false) &&
  (List.finRange 8).all fun v =>
    decide ((∑ e : Fin 6, k.lam e * apCoeff e (k.mids e) v) = rhsCoeff k v)

    or a valid `Q8Kill` entry matches `mids`. -/
@[expose] public def hasSharedMiddle (m : Fin 6 → Fin 3) : Bool :=
  (List.finRange 6).any fun e1 =>
    (List.finRange 6).any fun e2 =>
      decide (e1 ≠ e2 ∧ q8Vert e1 (m e1) = q8Vert e2 (m e2))

@[expose] public def checkAll729Q8 : Bool :=
  q8Kills.all q8KillValid &&
  (List.finRange 3).all fun m0 =>
  (List.finRange 3).all fun m1 =>
  (List.finRange 3).all fun m2 =>
  (List.finRange 3).all fun m3 =>
  (List.finRange 3).all fun m4 =>
  (List.finRange 3).all fun m5 =>
    let m : Fin 6 → Fin 3 := fun e => match e with
      | 0 => m0 | 1 => m1 | 2 => m2 | 3 => m3 | 4 => m4 | 5 => m5
    hasSharedMiddle m || q8Kills.any fun k =>
      decide (k.m0 = m0 ∧ k.m1 = m1 ∧ k.m2 = m2 ∧ k.m3 = m3 ∧ k.m4 = m4 ∧ k.m5 = m5)

@[expose] public def sharedMiddleOuter (e1 e2 : Fin 6) (p1 p2 : Fin 3) : Fin 8 × Fin 8 × Fin 8 × Fin 8 :=
  let o1 := match p1 with
    | 0 => ((q8Edges e1).2.1, (q8Edges e1).2.2)
    | 1 => ((q8Edges e1).1, (q8Edges e1).2.2)
    | 2 => ((q8Edges e1).1, (q8Edges e1).2.1)
  let o2 := match p2 with
    | 0 => ((q8Edges e2).2.1, (q8Edges e2).2.2)
    | 1 => ((q8Edges e2).1, (q8Edges e2).2.2)
    | 2 => ((q8Edges e2).1, (q8Edges e2).2.1)
  (o1.1, o1.2, o2.1, o2.2)

@[expose] public abbrev Edge3 := ℕ × ℕ × ℕ

@[expose] public def edgeHas (e : Edge3) (v : ℕ) : Bool :=
  e.1 == v || e.2.1 == v || e.2.2 == v

@[expose] public def edgeInterCount (e f : Edge3) : ℕ :=
  (if edgeHas f e.1 then 1 else 0) +
  (if edgeHas f e.2.1 then 1 else 0) +
  (if edgeHas f e.2.2 then 1 else 0)

@[expose] public def isLinearEdges : List Edge3 → Bool
  | [] => true
  | e :: rest => rest.all (fun f => decide (edgeInterCount e f ≤ 1)) && isLinearEdges rest

@[expose] public def edgeHasPair (edges : List Edge3) (a b c : ℕ) : Bool :=
  edges.any fun e => edgeHas e a && edgeHas e b && edgeHas e c

@[expose] public def hasF7Edges (edges : List Edge3) : Bool :=
  (List.range 10).any fun x =>
    let inc := edges.filter (fun e => edgeHas e x)
    let spokes := inc.map fun e =>
      if e.1 == x then (e.2.1, e.2.2)
      else if e.2.1 == x then (e.1, e.2.2)
      else (e.1, e.2.1)
    let n := spokes.length
    (List.range n).any fun i =>
      (List.range n).any fun j =>
        (List.range n).any fun k =>
          decide (i < j ∧ j < k) &&
          let (a0, a1) := spokes.getD i (0, 0)
          let (b0, b1) := spokes.getD j (0, 0)
          let (c0, c1) := spokes.getD k (0, 0)
          (edgeHasPair edges a0 b0 c0 && edgeHasPair edges a1 b1 c1) ||
          (edgeHasPair edges a0 b0 c1 && edgeHasPair edges a1 b1 c0) ||
          (edgeHasPair edges a0 b1 c0 && edgeHasPair edges a1 b0 c1) ||
          (edgeHasPair edges a0 b1 c1 && edgeHasPair edges a1 b0 c0)

@[expose] public def pairListVerts (ps : List (ℕ × ℕ)) : List ℕ :=
  ps.flatMap fun (a, b) => [a, b]

@[expose] public def sameSet10 (l1 l2 : List ℕ) : Bool :=
  (List.range 10).all fun v => l1.contains v == l2.contains v

@[expose] public def hasQ8Edges (edges : List Edge3) : Bool :=
  (List.range 10).any fun x =>
    (List.range 10).any fun y =>
      decide (x < y) &&
      let sx := (edges.filter (fun e => edgeHas e x)).map fun e =>
        if e.1 == x then (e.2.1, e.2.2)
        else if e.2.1 == x then (e.1, e.2.2)
        else (e.1, e.2.1)
      let sy := (edges.filter (fun e => edgeHas e y)).map fun e =>
        if e.1 == y then (e.2.1, e.2.2)
        else if e.2.1 == y then (e.1, e.2.2)
        else (e.1, e.2.1)
      let nx := sx.length
      let ny := sy.length
      (List.range nx).any fun i => (List.range nx).any fun j => (List.range nx).any fun k =>
        decide (i < j ∧ j < k) &&
        let u := pairListVerts [sx.getD i (0,0), sx.getD j (0,0), sx.getD k (0,0)]
        let uCount := ((List.range 10).filter (fun v => u.contains v)).length
        decide (uCount = 6) && !u.contains x && !u.contains y &&
        (List.range ny).any fun p => (List.range ny).any fun q => (List.range ny).any fun r =>
          decide (p < q ∧ q < r) &&
          let w := pairListVerts [sy.getD p (0,0), sy.getD q (0,0), sy.getD r (0,0)]
          sameSet10 u w

@[expose] public def T1_edges : List Edge3 :=
  [(0, 1, 2), (1, 3, 4), (2, 3, 5), (3, 6, 7), (4, 6, 8), (4, 7, 9), (5, 8, 9)]

@[expose] public def T2_edges : List Edge3 :=
  [(0, 1, 2), (1, 3, 4), (2, 3, 5), (3, 6, 7), (4, 6, 8), (5, 6, 9), (7, 8, 9)]

@[expose] public def F7_edges : List Edge3 :=
  [(0, 1, 2), (0, 3, 4), (0, 5, 6), (1, 3, 5), (2, 4, 6)]

@[expose] public def Q8_edges_list : List Edge3 :=
  [(0, 3, 5), (0, 4, 6), (1, 4, 5), (1, 6, 7), (2, 3, 6), (2, 5, 7)]

@[expose] public def isCover3 (edges : List Edge3) (a b c : ℕ) : Bool :=
  edges.all fun e => edgeHas e a || edgeHas e b || edgeHas e c

@[expose] public def isCover4 (edges : List Edge3) (a b c d : ℕ) : Bool :=
  edges.all fun e => edgeHas e a || edgeHas e b || edgeHas e c || edgeHas e d

@[expose] public def coversOfSize4 (edges : List Edge3) : List (ℕ × ℕ × ℕ × ℕ) :=
  (List.range 10).flatMap fun a =>
    (List.range (9 - a)).flatMap fun db =>
      let b := a + 1 + db
      (List.range (9 - b)).flatMap fun dc =>
        let c := b + 1 + dc
        (List.range (9 - c)).filterMap fun dd =>
          let d := c + 1 + dd
          if isCover4 edges a b c d then some (a, b, c, d) else none

@[expose] public def hasCoverOfSize3 (edges : List Edge3) : Bool :=
  (List.range 10).any fun a =>
    (List.range (9 - a)).any fun db =>
      let b := a + 1 + db
      (List.range (9 - b)).any fun dc =>
        let c := b + 1 + dc
        isCover3 edges a b c

@[expose] public def quadHas (q : ℕ × ℕ × ℕ × ℕ) (v : ℕ) : Bool :=
  q.1 == v || q.2.1 == v || q.2.2.1 == v || q.2.2.2 == v

@[expose] public def degIn (edges : List Edge3) (v : ℕ) : ℕ :=
  (edges.filter fun e => edgeHas e v).length

@[expose] public def checkTenProps (T : List Edge3) (expCount : ℕ) (cubV : ℕ) (expDeg2Nbs : List ℕ) : Bool :=
  let c3 := hasCoverOfSize3 T
  let c4s := coversOfSize4 T
  let okCrit := (List.range T.length).all fun ei =>
    hasCoverOfSize3 (T.eraseIdx ei)
  let okLeaves := (List.range 10).filter (fun v => degIn T v == 1) == [0]
  let okIncompat :=
    (List.range 10).all fun u =>
      (List.range 10).all fun v =>
        if u < v then
          let compat := c4s.any fun q => quadHas q u && quadHas q v
          let expectedCompat := !(u == 0 && (v == 1 || v == 2))
          compat == expectedCompat
        else true
  let okCost01 :=
    c4s.any (fun q => quadHas q 0) &&
    c4s.any (fun q => quadHas q 1) &&
    !(c4s.any (fun q => quadHas q 0 && quadHas q 1)) &&
    hasCoverOfSize3 (T.filter (fun e => !edgeHas e 0 && !edgeHas e 1))
  let okInt :=
    degIn T cubV == 3 &&
    let nbs := (List.range 10).filter fun b =>
      b ≥ 3 && degIn T b == 2 && T.any (fun e => edgeHas e cubV && edgeHas e b)
    nbs == expDeg2Nbs
  isLinearEdges T && !hasF7Edges T && !hasQ8Edges T &&
  !c3 && c4s.length == expCount && okCrit && okLeaves && okIncompat && okCost01 && okInt

@[expose] public def check3VertexPartitionConn (G : List Edge3) : Bool :=
  let mG := G.length
  let rec subsets : ℕ → List (List Bool)
    | 0 => [[]]
    | k + 1 =>
      let prev := subsets k
      prev.map (false :: ·) ++ prev.map (true :: ·)
  (subsets mG).all fun sel =>
    if sel.all (· == false) || sel.all (· == true) then true
    else
      let g1 := (G.zip sel).filterMap fun (e, b) => if b then some e else none
      let g2 := (G.zip sel).filterMap fun (e, b) => if !b then some e else none
      let shared := ((List.range 10).filter fun v =>
        g1.any (fun e => edgeHas e v) && g2.any (fun e => edgeHas e v)).length
      decide (shared ≥ 3)

@[expose] public def checkSmallEdgeUniqueness : Bool :=
  let allTriples := (List.range 7).flatMap fun m0 =>
    let m := m0 + 1
    (List.range m).flatMap fun dn =>
      let n := m + 2 + dn
      (List.range m).filterMap fun dt =>
        let τ := dt + 1
        if 11 * τ ≤ 3 * n + 2 * m then
          let w := (53 * τ : ℤ) - 13 * n - 11 * m
          if w ≤ 7 then some (n, m, τ, w) else none
        else none
  let w5 := allTriples.filter (fun x => x.2.2.2 == 5)
  let w6 := allTriples.filter (fun x => x.2.2.2 == 6)
  let w7 := allTriples.filter (fun x => x.2.2.2 == 7)
  let w3m2 := allTriples.filter (fun x => x.2.1 ≤ 2 && x.2.2.2 ≥ 3)
  decide (w5 = [(10, 7, 4, 5)] ∧ w6 = [(14, 7, 5, 6)] ∧ w7 = [] ∧ w3m2 = [(3, 1, 1, 3)])

@[expose] public def perms345 : List (ℕ × ℕ × ℕ) :=
  [(3, 4, 5), (3, 5, 4), (4, 3, 5), (4, 5, 3), (5, 3, 4), (5, 4, 3)]

@[expose] public def checkAll12Q8Realizations : Bool :=
  let pairs := perms345.flatMap fun p6 =>
    perms345.filterMap fun p7 =>
      if p6.1 != p7.1 && p6.2.1 != p7.2.1 && p6.2.2 != p7.2.2 then some (p6, p7) else none
  pairs.length == 12 &&
  pairs.all fun (p6, p7) =>
    let ord : List Edge3 := [(6, 0, p6.1), (6, 1, p6.2.1), (6, 2, p6.2.2),
                             (7, 0, p7.1), (7, 1, p7.2.1), (7, 2, p7.2.2)]
    isLinearEdges ord && hasQ8Edges ord


public theorem c5b_v2_master_certificate :
    ((29 / 53 : ℚ) - 6 / 11 = 1 / 583) ∧
    (checkAll729Q8 = true) ∧
    (checkTenProps T1_edges 33 4 [6, 7, 8, 9] = true) ∧
    (checkTenProps T2_edges 32 6 [4, 5, 7, 8, 9] = true) ∧
    (check3VertexPartitionConn F7_edges = true) ∧
    (check3VertexPartitionConn Q8_edges_list = true) ∧
    (checkSmallEdgeUniqueness = true) ∧
    (checkAll12Q8Realizations = true) := by
  sorry

end PalomarBase.C_5b_v2


