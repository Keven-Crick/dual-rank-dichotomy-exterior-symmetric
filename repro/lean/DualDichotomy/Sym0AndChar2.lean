/-
Copyright (c) 2026 Keven Crick · SPDX-License-Identifier: Apache-2.0

Exact All-n Characteristic-2 Border Rank of `wedge_n` and Complete Exact Rank & Border Rank
of Hollow Symmetric Multiplication `T_{sym0, n}`.
-/
import DualDichotomy.NoRank1LB
import WedgeRank.ExactBorderUB

namespace DualDichotomy

open WedgeRank

section Sym0AndChar2
variable {F : Type} [Field F]

/-! ## Indexing the `C(n, 2) + 1 = 1 + (n - 1) + C(n - 1, 2)` Curves -/

theorem choose2_plus_one_split (n : Nat) (hn : 1 ≤ n) :
    choose2 n + 1 = 1 + (n - 1) + choose2 (n - 1) := by
  have h2 := choose2_succ (n - 1)
  have h1 : n - 1 + 1 = n := by omega
  rw [h1] at h2
  omega

private theorem finSum_cast {m1 m2 : Nat} (h : m1 = m2) (f : Fin m1 → F) :
    finSum m1 f = finSum m2 (fun k => f ⟨k.val, by omega⟩) := by
  subst h; rfl

/-- Index `0` for `v_0`. -/
def idx0 (n : Nat) : Fin (choose2 n + 1) :=
  ⟨0, Nat.zero_lt_succ _⟩

/-- Index `i` (`1 ≤ i < n`) for single-shift curve `v_i`. -/
def idxSingle (n : Nat) (i : Fin n) (hi : 1 ≤ i.val) : Fin (choose2 n + 1) :=
  ⟨i.val, by
    have hsp := choose2_plus_one_split n (by omega)
    have := i.isLt; omega⟩

/-- Index `n + pairToFin q` (`q : Pair (n - 1)`) for pair-shift curve `v_{q.i+1, q.j+1}`. -/
def idxPair (n : Nat) (q : Pair (n - 1)) : Fin (choose2 n + 1) :=
  ⟨n + (pairToFin q).val, by
    have hn : 1 ≤ n := by have := q.i.isLt; omega
    have hsp := choose2_plus_one_split n hn
    have hq := (pairToFin q).isLt
    omega⟩

/-- Shift a pair `p : Pair n` with `p.i.val ≠ 0` down to `Pair (n - 1)`. -/
def shiftPair (n : Nat) (p : Pair n) (hp : p.i.val ≠ 0) : Pair (n - 1) :=
  ⟨⟨p.i.val - 1, by have := p.i.isLt; omega⟩,
   ⟨p.j.val - 1, by have := p.j.isLt; omega⟩,
   by have := p.hij; dsimp; omega⟩

theorem idxSingle_ne_idx0 {n : Nat} (i : Fin n) (hi : 1 ≤ i.val) :
    idxSingle n i hi ≠ idx0 n := fun h => by
  have hv := congrArg Fin.val h; dsimp [idxSingle, idx0] at hv; omega

theorem idxPair_ne_idx0 {n : Nat} (q : Pair (n - 1)) :
    idxPair n q ≠ idx0 n := fun h => by
  have hv := congrArg Fin.val h; dsimp [idxPair, idx0] at hv
  have := q.i.isLt; omega

theorem idxPair_ne_idxSingle {n : Nat} (q : Pair (n - 1)) (i : Fin n) (hi : 1 ≤ i.val) :
    idxPair n q ≠ idxSingle n i hi := fun h => by
  have hv := congrArg Fin.val h; dsimp [idxPair, idxSingle] at hv
  have := i.isLt; omega

theorem idxSingle_inj {n : Nat} {i j : Fin n} (hi : 1 ≤ i.val) (hj : 1 ≤ j.val)
    (heq : idxSingle n i hi = idxSingle n j hj) : i = j := by
  have hv := congrArg Fin.val heq; dsimp [idxSingle] at hv; exact Fin.ext hv

/-! ## Theorem 1: Universal Constant-Degree `D = 2` Border Rank `C(n, 2) + 1` of `sym0Tensor n` -/

private theorem kn_sub_lt {n : Nat} (k : Fin (choose2 n + 1)) (h0 : k.val ≠ 0) (hlt : ¬ (k.val < n)) :
    k.val - n < choose2 (n - 1) := by
  have hn : 1 ≤ n := by
    by_cases hz : n = 0
    · subst hz
      have hk : k.val < choose2 0 + 1 := k.isLt
      change k.val < 0 + 1 at hk
      omega
    · omega
  have hsp := choose2_plus_one_split n hn
  have hk := k.isLt; omega

/-- The `C(n, 2) + 1` symmetric linear curves `v_k(t) ∈ F[[t]]^n` for `D = 2`. -/
def sym0CurveA (n : Nat) (k : Fin (choose2 n + 1)) (x : Fin n) : FPS F :=
  if h0 : k.val = 0 then
    fun d => if d = 0 ∧ x.val = 0 then 1 else 0
  else if hlt : k.val < n then
    fun d =>
      if d = 0 ∧ x.val = 0 then 1
      else if d = 1 ∧ x.val = k.val then 1
      else 0
  else
    let q : Pair (n - 1) := finToPair (n - 1) ⟨k.val - n, kn_sub_lt k h0 hlt⟩
    fun d =>
      if d = 0 ∧ x.val = 0 then 1
      else if d = 1 ∧ (x.val = q.i.val + 1 ∨ x.val = q.j.val + 1) then 1
      else 0

/-- Mode-C combination curves `c_k(t)_p` for `D = 2`. -/
def sym0CurveC (n : Nat) (k : Fin (choose2 n + 1)) (p : Pair n) : FPS F :=
  if hp : p.i.val = 0 then
    if k.val = 0 then fun d => if d = 1 then -(1 : F) else 0
    else if k.val = p.j.val then fun d => if d = 1 then 1 else 0
    else fpsZero
  else
    if k.val = 0 then fpsOne
    else if k.val = p.i.val then fpsConst (-(1 : F))
    else if k.val = p.j.val then fpsConst (-(1 : F))
    else if k = idxPair n (shiftPair n p hp) then fpsOne
    else fpsZero

private theorem fpsMul_eval_0 (f g : FPS F) : fpsMul f g 0 = f 0 * g 0 := by
  unfold fpsMul; rw [finSum_succ 0]; unfold finSum; rw [Field.zero_add]; rfl

private theorem fpsMul_eval_1 (f g : FPS F) :
    fpsMul f g 1 = f 0 * g 1 + f 1 * g 0 := by
  unfold fpsMul; rw [finSum_succ 1, finSum_succ 0]; unfold finSum; rw [Field.zero_add]; rfl

private theorem fpsMul_eval_2 (f g : FPS F) :
    fpsMul f g 2 = f 0 * g 2 + f 1 * g 1 + f 2 * g 0 := by
  unfold fpsMul; rw [finSum_succ 2, finSum_succ 1, finSum_succ 0]; unfold finSum; rw [Field.zero_add]; rfl

private theorem sym0CurveA_idx0 (n : Nat) (x : Fin n) :
    sym0CurveA (F := F) n (idx0 n) x = fun d => if d = 0 ∧ x.val = 0 then 1 else 0 := by
  unfold sym0CurveA idx0; simp

private theorem sym0CurveA_idxSingle (n : Nat) (i : Fin n) (hi : 1 ≤ i.val) (x : Fin n) :
    sym0CurveA (F := F) n (idxSingle n i hi) x =
      fun d => if d = 0 ∧ x.val = 0 then 1 else if d = 1 ∧ x.val = i.val then 1 else 0 := by
  unfold sym0CurveA idxSingle
  have h0 : ¬ (i.val = 0) := by omega
  have hlt : i.val < n := i.isLt
  simp [h0, hlt]

private theorem sym0CurveA_idxPair (n : Nat) (q : Pair (n - 1)) (x : Fin n) :
    sym0CurveA (F := F) n (idxPair n q) x =
      fun d => if d = 0 ∧ x.val = 0 then 1
               else if d = 1 ∧ (x.val = q.i.val + 1 ∨ x.val = q.j.val + 1) then 1
               else 0 := by
  unfold sym0CurveA idxPair
  have hn : 1 ≤ n := by have := q.i.isLt; omega
  have h0 : ¬ (n + (pairToFin q).val = 0) := by omega
  have hlt : ¬ (n + (pairToFin q).val < n) := by omega
  simp only [h0, hlt, ↓reduceDIte]
  have hsub : (⟨n + (pairToFin q).val - n, kn_sub_lt (idxPair n q) h0 hlt⟩ : Fin (choose2 (n - 1))) =
      pairToFin q := Fin.ext (by dsimp; omega)
  rw [hsub, finToPair_pairToFin]

private theorem fpsMul_t_eval (f : FPS F) (d : Nat) :
    fpsMul f (fun t => if t = 1 then (1 : F) else 0) d = if d = 0 then 0 else f (d - 1) := by
  have heq : (fun t => if t = 1 then (1 : F) else 0) = fpsShiftUp 1 (fpsOne (F := F)) := by
    funext t; unfold fpsShiftUp fpsOne
    by_cases ht : t = 1
    · subst ht; simp
    · by_cases h0 : t < 1
      · simp [ht, h0]
      · have : t - 1 ≠ 0 := by omega
        simp [ht, h0, this]
  rw [heq, fpsMul_shiftUp_right]
  unfold fpsShiftUp
  by_cases hd : d = 0
  · subst hd; simp
  · have hnot : ¬ (d < 1) := by omega
    simp only [hd, hnot, ↓reduceIte, fpsMul_one]

private theorem fpsMul_neg_t_eval (f : FPS F) (d : Nat) :
    fpsMul f (fun t => if t = 1 then -(1 : F) else 0) d = if d = 0 then 0 else -f (d - 1) := by
  have heq : (fun t => if t = 1 then -(1 : F) else 0) = fpsNeg (fun t => if t = 1 then (1 : F) else 0) := by
    funext t; unfold fpsNeg; by_cases ht : t = 1 <;> simp [ht, Field.neg_zero]
  rw [heq, fpsMul_neg, fpsMul_t_eval]
  by_cases hd : d = 0 <;> simp [hd, Field.neg_zero]

private theorem fpsMul_const_neg1 (f : FPS F) (d : Nat) :
    fpsMul f (fpsConst (-(1 : F))) d = -f d := by
  have heq : fpsConst (-(1 : F)) = fpsNeg fpsOne := by
    funext t; unfold fpsConst fpsNeg fpsOne; by_cases h : t = 0 <;> simp [h, Field.neg_zero]
  rw [heq, fpsMul_neg, fpsMul_one]

private theorem finSum_two_support {m : Nat} {k1 k2 : Fin m} (hne : k1 ≠ k2) (f : Fin m → F)
    (hsupp : ∀ k, k ≠ k1 → k ≠ k2 → f k = 0) :
    finSum m f = f k1 + f k2 := by
  have hpt : ∀ k : Fin m, f k = (if k = k1 then f k1 else 0) + (if k = k2 then f k2 else 0) := by
    intro k
    by_cases h1 : k = k1
    · subst h1; simp [hne, Field.add_zero]
    · by_cases h2 : k = k2
      · subst h2; simp [h1, Field.zero_add]
      · simp [h1, h2, hsupp k h1 h2, Field.add_zero]
  rw [finSum_congr hpt, finSum_add, finSum_ite_eq m k1 (fun _ => f k1),
      finSum_ite_eq m k2 (fun _ => f k2)]

private theorem finSum_four_support {m : Nat} {k1 k2 k3 k4 : Fin m}
    (h12 : k1 ≠ k2) (h13 : k1 ≠ k3) (h14 : k1 ≠ k4)
    (h23 : k2 ≠ k3) (h24 : k2 ≠ k4) (h34 : k3 ≠ k4)
    (f : Fin m → F) (hsupp : ∀ k, k ≠ k1 → k ≠ k2 → k ≠ k3 → k ≠ k4 → f k = 0) :
    finSum m f = f k1 + f k2 + f k3 + f k4 := by
  have hpt : ∀ k : Fin m,
      f k = ((if k = k1 then f k1 else 0) + (if k = k2 then f k2 else 0)) +
            ((if k = k3 then f k3 else 0) + (if k = k4 then f k4 else 0)) := by
    intro k
    by_cases h1 : k = k1
    · subst h1; simp [h12, h13, h14, Field.add_zero]
    · by_cases h2 : k = k2
      · subst h2; simp [h1, h23, h24, Field.zero_add, Field.add_zero]
      · by_cases h3 : k = k3
        · subst h3; simp [h1, h2, h34, Field.zero_add, Field.add_zero]
        · by_cases h4 : k = k4
          · subst h4; simp [h1, h2, h3, Field.zero_add]
          · simp [h1, h2, h3, h4, hsupp k h1 h2 h3 h4, Field.add_zero]
  rw [finSum_congr hpt, finSum_add, finSum_add, finSum_add,
      finSum_ite_eq m k1 (fun _ => f k1), finSum_ite_eq m k2 (fun _ => f k2),
      finSum_ite_eq m k3 (fun _ => f k3), finSum_ite_eq m k4 (fun _ => f k4),
      ← Field.add_assoc]

-- Evaluation lemmas for `sym0CurveC`
private theorem sym0CurveC_p0_0 {n : Nat} {p : Pair n} (hp : p.i.val = 0) :
    sym0CurveC (F := F) n (idx0 n) p = fun d => if d = 1 then -(1 : F) else 0 := by
  unfold sym0CurveC idx0; simp only [hp, ↓reduceDIte, ↓reduceIte]

private theorem sym0CurveC_p0_j {n : Nat} {p : Pair n} (hp : p.i.val = 0) (hj : 1 ≤ p.j.val) :
    sym0CurveC (F := F) n (idxSingle n p.j hj) p = fun d => if d = 1 then 1 else 0 := by
  unfold sym0CurveC idxSingle
  have hne : ¬ (p.j.val = 0) := by omega
  simp only [hp, ↓reduceDIte, hne, ↓reduceIte]

private theorem sym0CurveC_p0_other {n : Nat} {p : Pair n} (hp : p.i.val = 0)
    (k : Fin (choose2 n + 1)) (hk0 : k.val ≠ 0) (hkj : k.val ≠ p.j.val) :
    sym0CurveC (F := F) n k p = fpsZero := by
  unfold sym0CurveC; simp only [hp, ↓reduceDIte, hk0, hkj, ↓reduceIte]

private theorem sym0CurveC_pp_0 {n : Nat} {p : Pair n} (hp : p.i.val ≠ 0) :
    sym0CurveC (F := F) n (idx0 n) p = fpsOne := by
  unfold sym0CurveC idx0; simp only [hp, ↓reduceDIte, ↓reduceIte]

private theorem sym0CurveC_pp_i {n : Nat} {p : Pair n} (hp : p.i.val ≠ 0) (hi : 1 ≤ p.i.val) :
    sym0CurveC (F := F) n (idxSingle n p.i hi) p = fpsConst (-(1 : F)) := by
  unfold sym0CurveC idxSingle
  simp only [hp, ↓reduceDIte, ↓reduceIte]

private theorem sym0CurveC_pp_j {n : Nat} {p : Pair n} (hp : p.i.val ≠ 0) (hj : 1 ≤ p.j.val) :
    sym0CurveC (F := F) n (idxSingle n p.j hj) p = fpsConst (-(1 : F)) := by
  unfold sym0CurveC idxSingle
  have h0 : ¬ (p.j.val = 0) := by omega
  have hij : ¬ (p.j.val = p.i.val) := by have := p.hij; omega
  simp only [hp, ↓reduceDIte, h0, hij, ↓reduceIte]

private theorem sym0CurveC_pp_q {n : Nat} {p : Pair n} (hp : p.i.val ≠ 0) :
    sym0CurveC (F := F) n (idxPair n (shiftPair n p hp)) p = fpsOne := by
  unfold sym0CurveC
  have hn : 1 ≤ n := by have := p.i.isLt; omega
  have h0 : ¬ ((idxPair n (shiftPair n p hp)).val = 0) := by unfold idxPair; dsimp; omega
  have hi : ¬ ((idxPair n (shiftPair n p hp)).val = p.i.val) := by unfold idxPair; dsimp; have := p.i.isLt; omega
  have hj : ¬ ((idxPair n (shiftPair n p hp)).val = p.j.val) := by unfold idxPair; dsimp; have := p.j.isLt; omega
  simp only [hp, ↓reduceDIte, h0, hi, hj, ↓reduceIte]

private theorem sym0CurveC_pp_other {n : Nat} {p : Pair n} (hp : p.i.val ≠ 0)
    (k : Fin (choose2 n + 1)) (hk0 : k.val ≠ 0) (hki : k.val ≠ p.i.val)
    (hkj : k.val ≠ p.j.val) (hkq : k ≠ idxPair n (shiftPair n p hp)) :
    sym0CurveC (F := F) n k p = fpsZero := by
  unfold sym0CurveC; simp only [hp, ↓reduceDIte, hk0, hki, hkj, hkq, ↓reduceIte]

/-- **Universal Constant-Degree `D = 2` Border-Rank Upper Bound for `sym0Tensor n` (`sym0_border_ub_all_n`):**
Over EVERY field `F` (arbitrary characteristic!) and EVERY `n ≥ 2`,
`R_bar_F(T_{sym0, n}) ≤ C(n, 2) + 1`. -/
theorem sym0_border_ub_all_n (n : Nat) (_hn : 2 ≤ n) :
    HasBorderRank n (sym0Tensor (F := F) n) (choose2 n + 1) := by
  refine ⟨2, sym0CurveA n, sym0CurveA n, sym0CurveC n, ?_, ?_⟩
  · -- Degrees `d < 2` (`d = 0` or `d = 1`) vanish!
    intro x y p d hd
    unfold fpsTensorEval
    by_cases hp : p.i.val = 0
    · have hj_pos : 1 ≤ p.j.val := by have := p.hij; omega
      let k0 := idx0 n
      let kj := idxSingle n p.j hj_pos
      have hne : k0 ≠ kj := (idxSingle_ne_idx0 p.j hj_pos).symm
      rw [finSum_two_support hne]
      · dsimp only [k0, kj]
        rw [sym0CurveC_p0_0 hp, sym0CurveC_p0_j hp hj_pos, fpsMul_neg_t_eval, fpsMul_t_eval]
        have hd01 : d = 0 ∨ d = 1 := by omega
        rcases hd01 with rfl | rfl
        · simp only [↓reduceIte, Field.add_zero]
        · simp only [Nat.one_ne_zero, ↓reduceIte, Nat.sub_self,
                     sym0CurveA_idx0, sym0CurveA_idxSingle, fpsMul_eval_0]
          exact Field.neg_add_cancel (F := F) _
      · intro k hk0 hkj
        rw [sym0CurveC_p0_other hp k (fun h => hk0 (Fin.ext h)) (fun h => hkj (Fin.ext h)), fpsMul_zero]
    · have hi_pos : 1 ≤ p.i.val := by omega
      have hj_pos : 1 ≤ p.j.val := by have := p.hij; omega
      let q := shiftPair n p hp
      let k0 := idx0 n
      let ki := idxSingle n p.i hi_pos
      let kj := idxSingle n p.j hj_pos
      let kq := idxPair n q
      have h0i : k0 ≠ ki := (idxSingle_ne_idx0 p.i hi_pos).symm
      have h0j : k0 ≠ kj := (idxSingle_ne_idx0 p.j hj_pos).symm
      have h0q : k0 ≠ kq := (idxPair_ne_idx0 q).symm
      have hij : ki ≠ kj := fun h => by
        have := idxSingle_inj hi_pos hj_pos h; have := congrArg Fin.val this; have := p.hij; omega
      have hiq : ki ≠ kq := (idxPair_ne_idxSingle q p.i hi_pos).symm
      have hjq : kj ≠ kq := (idxPair_ne_idxSingle q p.j hj_pos).symm
      rw [finSum_four_support h0i h0j h0q hij hiq hjq]
      · dsimp only [k0, ki, kj, kq]
        rw [sym0CurveC_pp_0 hp, sym0CurveC_pp_i hp hi_pos, sym0CurveC_pp_j hp hj_pos, sym0CurveC_pp_q hp,
            fpsMul_one, fpsMul_const_neg1, fpsMul_const_neg1, fpsMul_one]
        simp only [sym0CurveA_idx0, sym0CurveA_idxSingle, sym0CurveA_idxPair]
        have hqi : q.i.val + 1 = p.i.val := by dsimp [q, shiftPair]; omega
        have hqj : q.j.val + 1 = p.j.val := by dsimp [q, shiftPair]; omega
        have hd01 : d = 0 ∨ d = 1 := by omega
        have hpij := p.hij
        rcases hd01 with rfl | rfl
        · simp only [fpsMul_eval_0, Nat.zero_ne_one, false_and, ↓reduceIte]
          rw [Field.add_neg_cancel, Field.zero_add, Field.neg_add_cancel]
        · simp only [fpsMul_eval_1, hqi, hqj]
          have hi0 : ¬ (p.i.val = 0) := by omega
          have hj0 : ¬ (p.j.val = 0) := by omega
          have h0i' : ¬ (0 = p.i.val) := by omega
          have h0j' : ¬ (0 = p.j.val) := by omega
          have hij_ne : ¬ (p.i.val = p.j.val) := by omega
          have hji_ne : ¬ (p.j.val = p.i.val) := by omega
          by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0 <;>
            by_cases hxi : x.val = p.i.val <;> by_cases hxj : x.val = p.j.val <;>
            by_cases hyi : y.val = p.i.val <;> by_cases hyj : y.val = p.j.val
          all_goals first
            | omega
            | simp [hx0, hy0, hxi, hxj, hyi, hyj, hi0, hj0, h0i', h0j', hij_ne, hji_ne,
                    Field.one_mul, Field.zero_mul, Field.mul_zero,
                    Field.add_zero, Field.zero_add, Field.neg_zero, Field.neg_add_cancel]
      · intro k hk0 hki hkj hkq
        rw [sym0CurveC_pp_other hp k (fun h => hk0 (Fin.ext h)) (fun h => hki (Fin.ext h))
              (fun h => hkj (Fin.ext h)) hkq, fpsMul_zero]
  · -- Degree `d = 2` reproduces `sym0Tensor n x y p` identically!
    intro x y p
    unfold fpsTensorEval
    by_cases hp : p.i.val = 0
    · have hj_pos : 1 ≤ p.j.val := by have := p.hij; omega
      let k0 := idx0 n
      let kj := idxSingle n p.j hj_pos
      have hne : k0 ≠ kj := (idxSingle_ne_idx0 p.j hj_pos).symm
      rw [finSum_two_support hne]
      · dsimp only [k0, kj]
        rw [sym0CurveC_p0_0 hp, sym0CurveC_p0_j hp hj_pos, fpsMul_neg_t_eval, fpsMul_t_eval]
        have h20 : ¬ ((2 : Nat) = 0) := by omega
        simp only [h20, ↓reduceIte]
        change -(fpsMul (sym0CurveA n (idx0 n) x) (sym0CurveA n (idx0 n) y) 1) +
               fpsMul (sym0CurveA n (idxSingle n p.j hj_pos) x) (sym0CurveA n (idxSingle n p.j hj_pos) y) 1 = sym0Tensor n x y p
        simp only [sym0CurveA_idx0, sym0CurveA_idxSingle, fpsMul_eval_1]
        unfold sym0Tensor sym0Basis; dsimp only
        have hxi_iff : x = p.i ↔ x.val = 0 := ⟨fun h => by rw [h, hp], fun h => Fin.ext (by omega)⟩
        have hyi_iff : y = p.i ↔ y.val = 0 := ⟨fun h => by rw [h, hp], fun h => Fin.ext (by omega)⟩
        have hxj_iff : x = p.j ↔ x.val = p.j.val := ⟨fun h => congrArg Fin.val h, Fin.ext⟩
        have hyj_iff : y = p.j ↔ y.val = p.j.val := ⟨fun h => congrArg Fin.val h, Fin.ext⟩
        simp only [hxi_iff, hyi_iff, hxj_iff, hyj_iff]
        have hj0 : ¬ (p.j.val = 0) := by omega
        have h0j : ¬ (0 = p.j.val) := by omega
        by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0 <;>
          by_cases hxj : x.val = p.j.val <;> by_cases hyj : y.val = p.j.val
        all_goals first
          | omega
          | simp [hx0, hy0, hxj, hyj, hj0, h0j, Field.one_mul, Field.zero_mul, Field.mul_zero,
                  Field.add_zero, Field.zero_add, Field.neg_zero]
      · intro k hk0 hkj
        rw [sym0CurveC_p0_other hp k (fun h => hk0 (Fin.ext h)) (fun h => hkj (Fin.ext h)), fpsMul_zero]
    · have hi_pos : 1 ≤ p.i.val := by omega
      have hj_pos : 1 ≤ p.j.val := by have := p.hij; omega
      let q := shiftPair n p hp
      let k0 := idx0 n
      let ki := idxSingle n p.i hi_pos
      let kj := idxSingle n p.j hj_pos
      let kq := idxPair n q
      have h0i : k0 ≠ ki := (idxSingle_ne_idx0 p.i hi_pos).symm
      have h0j : k0 ≠ kj := (idxSingle_ne_idx0 p.j hj_pos).symm
      have h0q : k0 ≠ kq := (idxPair_ne_idx0 q).symm
      have hij : ki ≠ kj := fun h => by
        have := idxSingle_inj hi_pos hj_pos h; have := congrArg Fin.val this; have := p.hij; omega
      have hiq : ki ≠ kq := (idxPair_ne_idxSingle q p.i hi_pos).symm
      have hjq : kj ≠ kq := (idxPair_ne_idxSingle q p.j hj_pos).symm
      rw [finSum_four_support h0i h0j h0q hij hiq hjq]
      · dsimp only [k0, ki, kj, kq]
        rw [sym0CurveC_pp_0 hp, sym0CurveC_pp_i hp hi_pos, sym0CurveC_pp_j hp hj_pos, sym0CurveC_pp_q hp,
            fpsMul_one, fpsMul_const_neg1, fpsMul_const_neg1, fpsMul_one]
        simp only [sym0CurveA_idx0, sym0CurveA_idxSingle, sym0CurveA_idxPair, fpsMul_eval_2]
        have hqi : q.i.val + 1 = p.i.val := by dsimp [q, shiftPair]; omega
        have hqj : q.j.val + 1 = p.j.val := by dsimp [q, shiftPair]; omega
        unfold sym0Tensor sym0Basis; dsimp only
        have hxi_iff : x = p.i ↔ x.val = p.i.val := ⟨fun h => congrArg Fin.val h, Fin.ext⟩
        have hyi_iff : y = p.i ↔ y.val = p.i.val := ⟨fun h => congrArg Fin.val h, Fin.ext⟩
        have hxj_iff : x = p.j ↔ x.val = p.j.val := ⟨fun h => congrArg Fin.val h, Fin.ext⟩
        have hyj_iff : y = p.j ↔ y.val = p.j.val := ⟨fun h => congrArg Fin.val h, Fin.ext⟩
        simp only [hqi, hqj, hxi_iff, hyi_iff, hxj_iff, hyj_iff]
        have hpij := p.hij
        have hi0 : ¬ (p.i.val = 0) := by omega
        have hj0 : ¬ (p.j.val = 0) := by omega
        have hij_ne : ¬ (p.i.val = p.j.val) := by omega
        have hji_ne : ¬ (p.j.val = p.i.val) := by omega
        by_cases hxi : x.val = p.i.val <;> by_cases hxj : x.val = p.j.val <;>
          by_cases hyi : y.val = p.i.val <;> by_cases hyj : y.val = p.j.val
        all_goals first
          | omega
          | simp [hxi, hxj, hyi, hyj, hi0, hj0, hij_ne, hji_ne,
                  Field.one_mul, Field.zero_mul, Field.mul_zero,
                  Field.add_zero, Field.zero_add, Field.neg_zero, Field.neg_add_cancel]
      · intro k hk0 hki hkj hkq
        rw [sym0CurveC_pp_other hp k (fun h => hk0 (Fin.ext h)) (fun h => hki (Fin.ext h))
              (fun h => hkj (Fin.ext h)) hkq, fpsMul_zero]

/-- **THEOREM 1 (`sym0_exact_border_rank_all_fields`):**
Over EVERY field `F` (arbitrary characteristic) and EVERY `n ≥ 2`,
the exact algebraic border rank of hollow symmetric multiplication `T_{sym0, n}` is `C(n, 2) + 1`. -/
theorem sym0_exact_border_rank_all_fields (n : Nat) (hn : 2 ≤ n) :
    HasBorderRank n (sym0Tensor (F := F) n) (choose2 n + 1) ∧
    ∀ r, HasBorderRank n (sym0Tensor (F := F) n) r → choose2 n + 1 ≤ r :=
  ⟨sym0_border_ub_all_n n hn, fun r h => sym0_border_lb_choose2_plus_one n r hn h⟩

/-- **THEOREM 2 (`wedge_char2_exact_border_rank_all_n` — closing Open Problem 1 of doi:10.5281/zenodo.25728690):**
Over EVERY field `F` with `char F = 2` and EVERY `n ≥ 2`,
the exact algebraic border rank of the canonical exterior product `wedge_n` is `C(n, 2) + 1`. -/
theorem wedge_char2_exact_border_rank_all_n (h2 : Field.CharEqTwo F) (n : Nat) (hn : 2 ≤ n) :
    HasBorderRank n (wedgeTensor (F := F) n) (choose2 n + 1) ∧
    ∀ r, HasBorderRank n (wedgeTensor (F := F) n) r → choose2 n + 1 ≤ r := by
  rw [wedgeTensor_eq_sym0Tensor_of_charEqTwo h2 n]
  exact sym0_exact_border_rank_all_fields n hn

/-! ## Theorem 3: Exact Closed-Form `ℤ[1/4]` Ordinary Rank `C(n, 2) + 1` of `sym0Tensor n` (`char F ≠ 2`) -/

def sym0SignVec (n : Nat) (k : Fin (choose2 n + 1)) (x : Fin n) : F :=
  if h0 : k.val = 0 then 1
  else if hlt : k.val < n then
    if x.val = k.val then -(1 : F) else 1
  else
    let q : Pair (n - 1) := finToPair (n - 1) ⟨k.val - n, kn_sub_lt k h0 hlt⟩
    if x.val = q.i.val + 1 ∨ x.val = q.j.val + 1 then -(1 : F) else 1

private theorem sym0SignVec_idx0 (n : Nat) (x : Fin n) :
    sym0SignVec (F := F) n (idx0 n) x = 1 := by
  unfold sym0SignVec idx0; simp

private theorem sym0SignVec_idxSingle (n : Nat) (i : Fin n) (hi : 1 ≤ i.val) (x : Fin n) :
    sym0SignVec (F := F) n (idxSingle n i hi) x = if x.val = i.val then -(1 : F) else 1 := by
  unfold sym0SignVec idxSingle
  have h0 : ¬ (i.val = 0) := by omega
  have hlt : i.val < n := i.isLt
  simp [h0, hlt]

private theorem sym0SignVec_idxPair (n : Nat) (q : Pair (n - 1)) (x : Fin n) :
    sym0SignVec (F := F) n (idxPair n q) x =
      if x.val = q.i.val + 1 ∨ x.val = q.j.val + 1 then -(1 : F) else 1 := by
  unfold sym0SignVec idxPair
  have hn : 1 ≤ n := by have := q.i.isLt; omega
  have h0 : ¬ (n + (pairToFin q).val = 0) := by omega
  have hlt : ¬ (n + (pairToFin q).val < n) := by omega
  simp only [h0, hlt, ↓reduceDIte]
  have hsub : (⟨n + (pairToFin q).val - n, kn_sub_lt (idxPair n q) h0 hlt⟩ : Fin (choose2 (n - 1))) =
      pairToFin q := Fin.ext (by dsimp; omega)
  rw [hsub, finToPair_pairToFin]

private def halfF : F := Field.inv (Field.ofNat (F := F) 2)
private def quarterF : F := halfF * halfF

private theorem two_mul_halfF (h2 : Field.CharNeTwo F) :
    Field.ofNat (F := F) 2 * halfF = 1 :=
  Field.mul_inv_cancel _ h2

private theorem four_mul_quarterF (h2 : Field.CharNeTwo F) :
    Field.ofNat (F := F) 4 * quarterF = 1 := by
  have h4 : Field.ofNat (F := F) 4 = Field.ofNat 2 * Field.ofNat 2 := by
    rw [← Field.ofNat_mul]
  rw [h4]; unfold quarterF
  rw [Field.mul_assoc, ← Field.mul_assoc (Field.ofNat 2) halfF, two_mul_halfF h2,
      Field.one_mul, two_mul_halfF h2]

def sym0SignC (n : Nat) (k : Fin (choose2 n + 1)) (p : Pair n) : F :=
  if hp : p.i.val = 0 then
    let i0 := p.j.val
    if h0 : k.val = 0 then halfF - Field.ofNat (n - 2) * quarterF
    else if _hi : k.val = i0 then -(halfF - Field.ofNat (n - 2) * quarterF)
    else if hlt : k.val < n then quarterF
    else
      let q : Pair (n - 1) := finToPair (n - 1) ⟨k.val - n, kn_sub_lt k h0 hlt⟩
      if q.i.val + 1 = i0 ∨ q.j.val + 1 = i0 then -quarterF else 0
  else
    if k.val = 0 then quarterF
    else if k.val = p.i.val then -quarterF
    else if k.val = p.j.val then -quarterF
    else if k = idxPair n (shiftPair n p hp) then quarterF
    else 0

-- Clean evaluation lemmas for `sym0SignC`
private theorem sym0SignC_p0_0 {n : Nat} {p : Pair n} (hp : p.i.val = 0) :
    sym0SignC (F := F) n (idx0 n) p = halfF - Field.ofNat (n - 2) * quarterF := by
  unfold sym0SignC idx0; simp only [hp, ↓reduceDIte]

private theorem sym0SignC_p0_i0 {n : Nat} {p : Pair n} (hp : p.i.val = 0) (hj : 1 ≤ p.j.val) :
    sym0SignC (F := F) n (idxSingle n p.j hj) p = -(halfF - Field.ofNat (n - 2) * quarterF) := by
  unfold sym0SignC idxSingle
  have hne : ¬ (p.j.val = 0) := by omega
  simp only [hp, ↓reduceDIte, hne]

private theorem sym0SignC_p0_single {n : Nat} {p : Pair n} (hp : p.i.val = 0)
    (j : Fin n) (hj : 1 ≤ j.val) (hne : j.val ≠ p.j.val) :
    sym0SignC (F := F) n (idxSingle n j hj) p = quarterF := by
  unfold sym0SignC idxSingle
  have h0 : ¬ (j.val = 0) := by omega
  have hlt : j.val < n := j.isLt
  simp only [hp, ↓reduceDIte, h0, hne, hlt]

private theorem sym0SignC_p0_pair {n : Nat} {p : Pair n} (hp : p.i.val = 0) (q : Pair (n - 1)) :
    sym0SignC (F := F) n (idxPair n q) p =
      if q.i.val + 1 = p.j.val ∨ q.j.val + 1 = p.j.val then -quarterF else 0 := by
  unfold sym0SignC idxPair
  have hn : 1 ≤ n := by have := q.i.isLt; omega
  have h0 : ¬ (n + (pairToFin q).val = 0) := by omega
  have hi : ¬ (n + (pairToFin q).val = p.j.val) := by have := p.j.isLt; omega
  have hlt : ¬ (n + (pairToFin q).val < n) := by omega
  simp only [hp, ↓reduceDIte, h0, hi, hlt]
  have hsub : (⟨n + (pairToFin q).val - n, kn_sub_lt (idxPair n q) h0 hlt⟩ : Fin (choose2 (n - 1))) =
      pairToFin q := Fin.ext (by dsimp; omega)
  rw [hsub, finToPair_pairToFin]

private theorem sym0SignC_pp_0 {n : Nat} {p : Pair n} (hp : p.i.val ≠ 0) :
    sym0SignC (F := F) n (idx0 n) p = quarterF := by
  unfold sym0SignC idx0; simp only [hp, ↓reduceDIte, ↓reduceIte]

private theorem sym0SignC_pp_i {n : Nat} {p : Pair n} (hp : p.i.val ≠ 0) (hi : 1 ≤ p.i.val) :
    sym0SignC (F := F) n (idxSingle n p.i hi) p = -quarterF := by
  unfold sym0SignC idxSingle; simp only [hp, ↓reduceDIte, ↓reduceIte]

private theorem sym0SignC_pp_j {n : Nat} {p : Pair n} (hp : p.i.val ≠ 0) (hj : 1 ≤ p.j.val) :
    sym0SignC (F := F) n (idxSingle n p.j hj) p = -quarterF := by
  unfold sym0SignC idxSingle
  have h0 : ¬ (p.j.val = 0) := by omega
  have hij : ¬ (p.j.val = p.i.val) := by have := p.hij; omega
  simp only [hp, ↓reduceDIte, h0, hij, ↓reduceIte]

private theorem sym0SignC_pp_q {n : Nat} {p : Pair n} (hp : p.i.val ≠ 0) :
    sym0SignC (F := F) n (idxPair n (shiftPair n p hp)) p = quarterF := by
  unfold sym0SignC
  have hn : 1 ≤ n := by have := p.i.isLt; omega
  have h0 : ¬ ((idxPair n (shiftPair n p hp)).val = 0) := by unfold idxPair; dsimp; omega
  have hi : ¬ ((idxPair n (shiftPair n p hp)).val = p.i.val) := by unfold idxPair; dsimp; have := p.i.isLt; omega
  have hj : ¬ ((idxPair n (shiftPair n p hp)).val = p.j.val) := by unfold idxPair; dsimp; have := p.j.isLt; omega
  simp only [hp, ↓reduceDIte, h0, hi, hj, ↓reduceIte]

private theorem sym0SignC_pp_other {n : Nat} {p : Pair n} (hp : p.i.val ≠ 0)
    (k : Fin (choose2 n + 1)) (hk0 : k.val ≠ 0) (hki : k.val ≠ p.i.val)
    (hkj : k.val ≠ p.j.val) (hkq : k ≠ idxPair n (shiftPair n p hp)) :
    sym0SignC (F := F) n k p = 0 := by
  unfold sym0SignC; simp only [hp, ↓reduceDIte, hk0, hki, hkj, hkq, ↓reduceIte]

/-- Core 4-term identity: `(w_0 x w_0 y - w_i x w_i y - w_j x w_j y + w_{ij} x w_{ij} y) * (1/4) = H_{i, j}(x, y)`! -/
private theorem sym0_four_term_identity (h2 : Field.CharNeTwo F) {n : Nat}
    (i j : Fin n) (hi : 1 ≤ i.val) (hj : 1 ≤ j.val) (hij : i.val < j.val) (x y : Fin n) :
    let q : Pair (n - 1) :=
      ⟨⟨i.val - 1, by have := i.isLt; omega⟩,
       ⟨j.val - 1, by have := j.isLt; omega⟩, by dsimp; omega⟩
    (sym0SignVec (F := F) n (idx0 n) x * sym0SignVec n (idx0 n) y) * quarterF +
    (sym0SignVec n (idxSingle n i hi) x * sym0SignVec n (idxSingle n i hi) y) * (-quarterF) +
    (sym0SignVec n (idxSingle n j hj) x * sym0SignVec n (idxSingle n j hj) y) * (-quarterF) +
    (sym0SignVec n (idxPair n q) x * sym0SignVec n (idxPair n q) y) * quarterF =
    sym0Tensor n x y ⟨i, j, hij⟩ := by
  intro q
  simp only [sym0SignVec_idx0, sym0SignVec_idxSingle, sym0SignVec_idxPair]
  have hqi : q.i.val + 1 = i.val := by dsimp [q]; omega
  have hqj : q.j.val + 1 = j.val := by dsimp [q]; omega
  unfold sym0Tensor sym0Basis
  have hxi_iff : x = i ↔ x.val = i.val := ⟨fun h => congrArg Fin.val h, Fin.ext⟩
  have hyi_iff : y = i ↔ y.val = i.val := ⟨fun h => congrArg Fin.val h, Fin.ext⟩
  have hxj_iff : x = j ↔ x.val = j.val := ⟨fun h => congrArg Fin.val h, Fin.ext⟩
  have hyj_iff : y = j ↔ y.val = j.val := ⟨fun h => congrArg Fin.val h, Fin.ext⟩
  simp only [hqi, hqj, hxi_iff, hyi_iff, hxj_iff, hyj_iff]
  have h4q : quarterF (F := F) + quarterF + quarterF + quarterF = 1 := by
    have h4 : Field.ofNat (F := F) 4 = 1 + 1 + 1 + 1 := by
      rw [Field.ofNat_add 3 1, Field.ofNat_add 2 1, Field.ofNat_two, Field.ofNat_one]
    have hq := four_mul_quarterF h2
    rw [h4, Field.right_distrib, Field.right_distrib, Field.right_distrib, Field.one_mul] at hq
    exact hq
  have hij_ne : ¬ (i.val = j.val) := by omega
  have hji_ne : ¬ (j.val = i.val) := by omega
  by_cases hxi : x.val = i.val <;> by_cases hxj : x.val = j.val <;>
    by_cases hyi : y.val = i.val <;> by_cases hyj : y.val = j.val
  all_goals first
    | omega
    | (simp only [hxi, hxj, hyi, hyj, hij_ne, hji_ne, and_true, and_false,
                  or_true, or_false, ↓reduceIte,
                  Field.one_mul, Field.neg_mul, Field.mul_neg, Field.neg_neg]
       first
       | exact h4q
       | (rw [Field.add_neg_cancel, Field.zero_add, Field.neg_add_cancel])
       | (rw [Field.add_neg_cancel, Field.zero_add, Field.add_neg_cancel])
       | (rw [Field.add_assoc quarterF, Field.add_neg_cancel, Field.add_zero, Field.add_neg_cancel])
       | (rw [Field.add_assoc, Field.add_comm (-quarterF) quarterF, Field.add_neg_cancel,
              Field.add_zero, Field.add_neg_cancel])
       | (rw [← Field.add_assoc (-quarterF), Field.neg_add_cancel, Field.zero_add, Field.add_neg_cancel]))

/-- **Closed-Form `ℤ[1/4]` Ordinary Tensor Rank Upper Bound for `sym0Tensor n` (`char F ≠ 2`):**
`R_F(T_{sym0, n}) ≤ C(n, 2) + 1` for EVERY `n ≥ 2` and EVERY field `F` with `char F ≠ 2`! -/
theorem sym0_rank_ub_char_ne_two (h2 : Field.CharNeTwo F) (n : Nat) (hn : 2 ≤ n) :
    HasTensorRank n (sym0Tensor (F := F) n) (choose2 n + 1) := by
  refine ⟨sym0SignVec n, sym0SignVec n, sym0SignC n, fun x y p => ?_⟩
  symm
  by_cases hp : p.i.val = 0
  · let i0 := p.j
    have hi0_pos : 1 ≤ i0.val := by have := p.hij; omega
    let term : Fin (choose2 n + 1) → F := fun k =>
      sym0SignVec n k x * sym0SignVec n k y * sym0SignC n k p
    let w0xy : F := sym0SignVec n (idx0 n) x * sym0SignVec n (idx0 n) y
    let wi0xy : F := sym0SignVec n (idxSingle n i0 hi0_pos) x * sym0SignVec n (idxSingle n i0 hi0_pos) y
    let qOf : (j : Fin (n - 1)) → j.val + 1 ≠ i0.val → Pair (n - 1) := fun j hj =>
      if hlt : j.val + 1 < i0.val then
        ⟨j, ⟨i0.val - 1, by have := i0.isLt; omega⟩, by dsimp; omega⟩
      else
        ⟨⟨i0.val - 1, by have := i0.isLt; omega⟩, j, by dsimp; omega⟩
    let pairBlock : Fin (n - 1) → F := fun j =>
      if hj : j.val + 1 = i0.val then 0
      else
        let jf : Fin n := ⟨j.val + 1, by have := j.isLt; omega⟩
        let wjxy := sym0SignVec n (idxSingle n jf (by dsimp [jf]; omega)) x *
                    sym0SignVec n (idxSingle n jf (by dsimp [jf]; omega)) y
        let wqxy := sym0SignVec n (idxPair n (qOf j hj)) x * sym0SignVec n (idxPair n (qOf j hj)) y
        w0xy * quarterF + wi0xy * (-quarterF) + wjxy * (-quarterF) + wqxy * quarterF
    have hblock_eq : ∀ j : Fin (n - 1),
        pairBlock j =
          if j.val + 1 = i0.val then 0
          else if (x.val = i0.val ∧ y.val = j.val + 1) ∨ (x.val = j.val + 1 ∧ y.val = i0.val) then 1 else 0 := by
      intro j; dsimp only [pairBlock]
      by_cases hj : j.val + 1 = i0.val
      · simp only [hj, ↓reduceDIte, ↓reduceIte]
      · simp only [hj, ↓reduceDIte, ↓reduceIte]
        by_cases hlt : j.val + 1 < i0.val
        · have hqdef : qOf j hj = ⟨j, ⟨i0.val - 1, by have := i0.isLt; omega⟩, by dsimp; omega⟩ := by
            dsimp only [qOf]; simp only [hlt, ↓reduceDIte]
          rw [hqdef]
          have h4 := sym0_four_term_identity h2 ⟨j.val + 1, by have := j.isLt; omega⟩ i0
            (by dsimp; omega) hi0_pos (by dsimp; omega) x y
          dsimp only at h4
          have hqeq : (⟨⟨j.val + 1 - 1, by have := j.isLt; omega⟩, ⟨i0.val - 1, by have := i0.isLt; omega⟩,
              by dsimp; omega⟩ : Pair (n - 1)) = ⟨j, ⟨i0.val - 1, by have := i0.isLt; omega⟩, by dsimp; omega⟩ :=
            Pair.ext_val (Fin.ext (Nat.add_sub_cancel j.val 1)) rfl
          rw [hqeq] at h4
          have hrew : w0xy * quarterF + wi0xy * (-quarterF) +
              sym0SignVec n (idxSingle n ⟨j.val + 1, by have := j.isLt; omega⟩ (by dsimp; omega)) x *
              sym0SignVec n (idxSingle n ⟨j.val + 1, by have := j.isLt; omega⟩ (by dsimp; omega)) y * (-quarterF) +
              sym0SignVec n (idxPair n ⟨j, ⟨i0.val - 1, by have := i0.isLt; omega⟩, by dsimp; omega⟩) x *
              sym0SignVec n (idxPair n ⟨j, ⟨i0.val - 1, by have := i0.isLt; omega⟩, by dsimp; omega⟩) y * quarterF =
              sym0Tensor n x y ⟨⟨j.val + 1, by have := j.isLt; omega⟩, i0, by dsimp; omega⟩ := by
            rw [← h4]; dsimp only [w0xy, wi0xy]
            rw [Field.add_assoc (w0xy * quarterF), Field.add_comm (wi0xy * -quarterF),
                ← Field.add_assoc (w0xy * quarterF)]
          rw [hrew]; unfold sym0Tensor sym0Basis
          have h1 : (x = ⟨j.val + 1, by have := j.isLt; omega⟩ ∧ y = i0) ↔ (x.val = j.val + 1 ∧ y.val = i0.val) :=
            ⟨fun ⟨a, b⟩ => ⟨congrArg Fin.val a, congrArg Fin.val b⟩, fun ⟨a, b⟩ => ⟨Fin.ext a, Fin.ext b⟩⟩
          have h2' : (x = i0 ∧ y = ⟨j.val + 1, by have := j.isLt; omega⟩) ↔ (x.val = i0.val ∧ y.val = j.val + 1) :=
            ⟨fun ⟨a, b⟩ => ⟨congrArg Fin.val a, congrArg Fin.val b⟩, fun ⟨a, b⟩ => ⟨Fin.ext a, Fin.ext b⟩⟩
          simp only [h1, h2']
          by_cases c1 : x.val = i0.val ∧ y.val = j.val + 1 <;>
            by_cases c2 : x.val = j.val + 1 ∧ y.val = i0.val <;> simp [c1, c2]
        · have hqdef : qOf j hj = ⟨⟨i0.val - 1, by have := i0.isLt; omega⟩, j, by dsimp; omega⟩ := by
            dsimp only [qOf]; simp only [hlt, ↓reduceDIte]
          rw [hqdef]
          have h4 := sym0_four_term_identity h2 i0 ⟨j.val + 1, by have := j.isLt; omega⟩
            hi0_pos (by dsimp; omega) (by dsimp; omega) x y
          dsimp only at h4
          have hqeq : (⟨⟨i0.val - 1, by have := i0.isLt; omega⟩, ⟨j.val + 1 - 1, by have := j.isLt; omega⟩,
              by dsimp; omega⟩ : Pair (n - 1)) = ⟨⟨i0.val - 1, by have := i0.isLt; omega⟩, j, by dsimp; omega⟩ :=
            Pair.ext_val rfl (Fin.ext (Nat.add_sub_cancel j.val 1))
          rw [hqeq] at h4
          rw [h4]; unfold sym0Tensor sym0Basis
          have h1 : (x = i0 ∧ y = ⟨j.val + 1, by have := j.isLt; omega⟩) ↔ (x.val = i0.val ∧ y.val = j.val + 1) :=
            ⟨fun ⟨a, b⟩ => ⟨congrArg Fin.val a, congrArg Fin.val b⟩, fun ⟨a, b⟩ => ⟨Fin.ext a, Fin.ext b⟩⟩
          have h2' : (x = ⟨j.val + 1, by have := j.isLt; omega⟩ ∧ y = i0) ↔ (x.val = j.val + 1 ∧ y.val = i0.val) :=
            ⟨fun ⟨a, b⟩ => ⟨congrArg Fin.val a, congrArg Fin.val b⟩, fun ⟨a, b⟩ => ⟨Fin.ext a, Fin.ext b⟩⟩
          simp only [h1, h2']
          by_cases c1 : x.val = i0.val ∧ y.val = j.val + 1 <;>
            by_cases c2 : x.val = j.val + 1 ∧ y.val = i0.val <;> simp [c1, c2]
    have hsum_decomp : finSum (choose2 n + 1) term =
        (w0xy * halfF - wi0xy * halfF) - finSum (n - 1) pairBlock := by
      have hsp : choose2 n + 1 = (1 + (n - 1)) + choose2 (n - 1) := choose2_plus_one_split n (by omega)
      rw [finSum_cast hsp term, finSum_add_split (1 + (n - 1)) (choose2 (n - 1)), finSum_add_split 1 (n - 1)]
      have hA : finSum 1 (fun k => term ⟨k.val, by omega⟩) =
          w0xy * halfF - w0xy * (Field.ofNat (n - 2) * quarterF) := by
        rw [finSum_succ 0]; unfold finSum; rw [Field.zero_add]; dsimp only [term]
        have hk0 : (⟨0, by omega⟩ : Fin (choose2 n + 1)) = idx0 n := rfl
        rw [hk0, sym0SignC_p0_0 hp, Field.mul_sub]
      have hB : finSum (n - 1) (fun j => term ⟨1 + j.val, by omega⟩) =
          (-wi0xy * halfF + wi0xy * (Field.ofNat (n - 2) * quarterF)) +
          finSum (n - 1) (fun j =>
            if j.val + 1 = i0.val then 0
            else sym0SignVec n (idxSingle n ⟨j.val + 1, by have := j.isLt; omega⟩ (by dsimp; omega)) x *
                 sym0SignVec n (idxSingle n ⟨j.val + 1, by have := j.isLt; omega⟩ (by dsimp; omega)) y * quarterF) := by
        let i0' : Fin (n - 1) := ⟨i0.val - 1, by have := i0.isLt; omega⟩
        have hpt : ∀ j : Fin (n - 1),
            term ⟨1 + j.val, by omega⟩ =
            (if j = i0' then -wi0xy * halfF + wi0xy * (Field.ofNat (n - 2) * quarterF) else 0) +
            (if j.val + 1 = i0.val then 0
             else sym0SignVec n (idxSingle n ⟨j.val + 1, by have := j.isLt; omega⟩ (by dsimp; omega)) x *
                  sym0SignVec n (idxSingle n ⟨j.val + 1, by have := j.isLt; omega⟩ (by dsimp; omega)) y * quarterF) := by
          intro j; dsimp only [term]
          have hjeq : (j = i0') ↔ (j.val + 1 = i0.val) :=
            ⟨fun h => by rw [h]; dsimp [i0']; omega, fun h => Fin.ext (by dsimp [i0']; omega)⟩
          by_cases hj : j.val + 1 = i0.val
          · have hji : j = i0' := hjeq.mpr hj
            have hk_eq : (⟨1 + j.val, by omega⟩ : Fin (choose2 n + 1)) = idxSingle n i0 hi0_pos :=
              Fin.ext (by dsimp [idxSingle]; omega)
            rw [hk_eq, sym0SignC_p0_i0 hp hi0_pos]
            simp only [hj, ↓reduceIte]; simp only [hji, ↓reduceIte, Field.add_zero]
            change wi0xy * -(halfF - Field.ofNat (n - 2) * quarterF) = _
            rw [Field.mul_neg, Field.mul_sub, Field.sub_eq_add_neg, Field.neg_add, Field.neg_neg, Field.neg_mul]
          · have hji : ¬ (j = i0') := fun h => hj (hjeq.mp h)
            have hk_eq : (⟨1 + j.val, by omega⟩ : Fin (choose2 n + 1)) =
                idxSingle n ⟨j.val + 1, by have := j.isLt; omega⟩ (by dsimp; omega) :=
              Fin.ext (by dsimp [idxSingle]; omega)
            rw [hk_eq, sym0SignC_p0_single hp ⟨j.val + 1, by have := j.isLt; omega⟩ (by dsimp; omega) hj]
            simp only [hj, hji, ↓reduceIte, Field.zero_add]
        rw [finSum_congr hpt, finSum_add, finSum_ite_eq (n - 1) i0']
      have hC : finSum (choose2 (n - 1)) (fun k => term ⟨1 + (n - 1) + k.val, by omega⟩) =
          finSum (n - 1) (fun j =>
            if hj : j.val + 1 = i0.val then 0
            else -(sym0SignVec n (idxPair n (qOf j hj)) x * sym0SignVec n (idxPair n (qOf j hj)) y * quarterF)) := by
        have hexpC : ∀ k : Fin (choose2 (n - 1)),
            term ⟨1 + (n - 1) + k.val, by omega⟩ =
            finSum (n - 1) (fun j =>
              if hj : j.val + 1 = i0.val then 0
              else if k = pairToFin (qOf j hj) then
                -(sym0SignVec n (idxPair n (qOf j hj)) x * sym0SignVec n (idxPair n (qOf j hj)) y * quarterF)
              else 0) := by
          intro k; dsimp only [term]
          let q := finToPair (n - 1) k
          have hk_idx : (⟨1 + (n - 1) + k.val, by omega⟩ : Fin (choose2 n + 1)) = idxPair n q := by
            apply Fin.ext; dsimp [idxPair, q]; rw [pairToFin_finToPair]; omega
          rw [hk_idx, sym0SignC_p0_pair hp q]
          by_cases hqi : q.i.val + 1 = i0.val
          · simp only [i0] at hqi; simp only [hqi, true_or, ↓reduceIte, Field.mul_neg]
            have hmatch : ∀ j : Fin (n - 1),
                (if hj : j.val + 1 = i0.val then (0 : F)
                 else if k = pairToFin (qOf j hj) then
                   -(sym0SignVec n (idxPair n (qOf j hj)) x * sym0SignVec n (idxPair n (qOf j hj)) y * quarterF)
                 else 0) =
                if j = q.j then -(sym0SignVec n (idxPair n q) x * sym0SignVec n (idxPair n q) y * quarterF) else 0 := by
              intro j
              by_cases hjq : j = q.j
              · subst hjq
                have hjne : ¬ (q.j.val + 1 = i0.val) := by have := q.hij; omega
                have hqeq : qOf q.j hjne = q := by
                  dsimp only [qOf]; have hnot : ¬ (q.j.val + 1 < i0.val) := by have := q.hij; omega
                  simp only [hnot, ↓reduceDIte]; exact Pair.ext_val (Fin.ext (by dsimp; omega)) rfl
                have hkeq : k = pairToFin (qOf q.j hjne) := by rw [hqeq]; exact (pairToFin_finToPair (n - 1) k).symm
                simp only [hjne, ↓reduceDIte, hkeq, ↓reduceIte, hqeq]
              · simp only [hjq, ↓reduceIte]
                by_cases hj0 : j.val + 1 = i0.val
                · simp only [hj0, ↓reduceDIte]
                · simp only [hj0, ↓reduceDIte]
                  have hkne : ¬ (k = pairToFin (qOf j hj0)) := by
                    intro hk; apply hjq
                    have heq : q = qOf j hj0 := by dsimp [q]; rw [hk, finToPair_pairToFin]
                    dsimp only [qOf] at heq
                    by_cases hlt : j.val + 1 < i0.val
                    · simp only [hlt, ↓reduceDIte] at heq
                      have h1 := congrArg (fun z => z.i.val) heq; dsimp at h1; omega
                    · simp only [hlt, ↓reduceDIte] at heq
                      have h2 := congrArg Pair.j heq; dsimp at h2; exact h2.symm
                  simp only [hkne, ↓reduceIte]
            rw [finSum_congr hmatch, finSum_ite_eq (n - 1) q.j]
          · by_cases hqj : q.j.val + 1 = i0.val
            · simp only [i0] at hqj; simp only [hqj, or_true, ↓reduceIte, Field.mul_neg]
              have hmatch : ∀ j : Fin (n - 1),
                  (if hj : j.val + 1 = i0.val then (0 : F)
                   else if k = pairToFin (qOf j hj) then
                     -(sym0SignVec n (idxPair n (qOf j hj)) x * sym0SignVec n (idxPair n (qOf j hj)) y * quarterF)
                   else 0) =
                  if j = q.i then -(sym0SignVec n (idxPair n q) x * sym0SignVec n (idxPair n q) y * quarterF) else 0 := by
                intro j
                by_cases hjq : j = q.i
                · subst hjq
                  have hjne : ¬ (q.i.val + 1 = i0.val) := by have := q.hij; omega
                  have hqeq : qOf q.i hjne = q := by
                    dsimp only [qOf]; have hlt : q.i.val + 1 < i0.val := by have := q.hij; omega
                    simp only [hlt, ↓reduceDIte]; exact Pair.ext_val rfl (Fin.ext (by dsimp; omega))
                  have hkeq : k = pairToFin (qOf q.i hjne) := by rw [hqeq]; exact (pairToFin_finToPair (n - 1) k).symm
                  simp only [hjne, ↓reduceDIte, hkeq, ↓reduceIte, hqeq]
                · simp only [hjq, ↓reduceIte]
                  by_cases hj0 : j.val + 1 = i0.val
                  · simp only [hj0, ↓reduceDIte]
                  · simp only [hj0, ↓reduceDIte]
                    have hkne : ¬ (k = pairToFin (qOf j hj0)) := by
                      intro hk; apply hjq
                      have heq : q = qOf j hj0 := by dsimp [q]; rw [hk, finToPair_pairToFin]
                      dsimp only [qOf] at heq
                      by_cases hlt : j.val + 1 < i0.val
                      · simp only [hlt, ↓reduceDIte] at heq
                        have h1 := congrArg Pair.i heq; dsimp at h1; exact h1.symm
                      · simp only [hlt, ↓reduceDIte] at heq
                        have h2 := congrArg (fun z => z.j.val) heq; dsimp at h2; omega
                    simp only [hkne, ↓reduceIte]
              rw [finSum_congr hmatch, finSum_ite_eq (n - 1) q.i]
            · simp only [i0] at hqi hqj; simp only [hqi, hqj, or_self, ↓reduceIte, Field.mul_zero]
              symm; rw [finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
              intro j
              by_cases hj0 : j.val + 1 = i0.val
              · simp only [hj0, ↓reduceDIte]
              · simp only [hj0, ↓reduceDIte]
                have hkne : ¬ (k = pairToFin (qOf j hj0)) := by
                  intro hk
                  have heq : q = qOf j hj0 := by dsimp [q]; rw [hk, finToPair_pairToFin]
                  dsimp only [qOf] at heq
                  by_cases hlt : j.val + 1 < i0.val
                  · simp only [hlt, ↓reduceDIte] at heq
                    have h2 := congrArg (fun z => z.j.val) heq; dsimp at h2; omega
                  · simp only [hlt, ↓reduceDIte] at heq
                    have h1 := congrArg (fun z => z.i.val) heq; dsimp at h1; omega
                simp only [hkne, ↓reduceIte]
        rw [finSum_congr hexpC, finSum_swap (choose2 (n - 1)) (n - 1)]
        apply finSum_congr; intro j
        by_cases hj0 : j.val + 1 = i0.val
        · simp only [hj0, ↓reduceDIte, finSum_const_zero]
        · simp only [hj0, ↓reduceDIte]
          rw [finSum_ite_eq (choose2 (n - 1)) (pairToFin (qOf j hj0))]
      rw [hA, hB, hC]
      have hcnt : ∀ c : F,
          finSum (n - 1) (fun j => if j.val + 1 = i0.val then (0 : F) else c) = Field.ofNat (n - 2) * c := by
        intro c
        let i0' : Fin (n - 1) := ⟨i0.val - 1, by have := i0.isLt; omega⟩
        have hpt : ∀ j : Fin (n - 1),
            (if j.val + 1 = i0.val then (0 : F) else c) = c - (if j = i0' then c else 0) := by
          intro j
          have hjeq : (j = i0') ↔ (j.val + 1 = i0.val) :=
            ⟨fun h => by rw [h]; dsimp [i0']; omega, fun h => Fin.ext (by dsimp [i0']; omega)⟩
          by_cases hj : j.val + 1 = i0.val
          · have hji : j = i0' := hjeq.mpr hj
            simp only [hj, ↓reduceIte]; simp only [hji, ↓reduceIte, Field.sub_self]
          · have hji : ¬ (j = i0') := fun h => hj (hjeq.mp h)
            simp only [hj, hji, ↓reduceIte, Field.sub_zero]
        rw [finSum_congr hpt, finSum_sub, finSum_ite_eq (n - 1) i0']
        have hconst : ∀ m : Nat, finSum m (fun _ : Fin m => c) = Field.ofNat m * c := by
          intro m; induction m with
          | zero => simp [Field.ofNat_zero, Field.zero_mul]
          | succ m ihm =>
            rw [finSum_succ m, ihm, Field.ofNat_add, Field.ofNat_one, Field.right_distrib, Field.one_mul]
        rw [hconst (n - 1)]
        have hn1 : n - 1 = (n - 2) + 1 := by omega
        rw [hn1, Field.ofNat_add, Field.ofNat_one, Field.right_distrib, Field.one_mul, Field.add_sub_cancel]
      have hblk_neg : - finSum (n - 1) pairBlock =
          -(w0xy * (Field.ofNat (n - 2) * quarterF)) + wi0xy * (Field.ofNat (n - 2) * quarterF) +
          (finSum (n - 1) (fun j =>
            if j.val + 1 = i0.val then 0
            else sym0SignVec n (idxSingle n ⟨j.val + 1, by have := j.isLt; omega⟩ (by dsimp; omega)) x *
                 sym0SignVec n (idxSingle n ⟨j.val + 1, by have := j.isLt; omega⟩ (by dsimp; omega)) y * quarterF) +
           finSum (n - 1) (fun j =>
            if hj : j.val + 1 = i0.val then 0
            else -(sym0SignVec n (idxPair n (qOf j hj)) x * sym0SignVec n (idxPair n (qOf j hj)) y * quarterF))) := by
        rw [← finSum_neg, ← finSum_add]
        have h1 : -(w0xy * (Field.ofNat (n - 2) * quarterF)) =
            finSum (n - 1) (fun j => if j.val + 1 = i0.val then (0 : F) else -(w0xy * quarterF)) := by
          rw [hcnt, Field.mul_neg, ← Field.mul_assoc, Field.mul_comm w0xy (Field.ofNat (n - 2)), Field.mul_assoc]
        have h2' : wi0xy * (Field.ofNat (n - 2) * quarterF) =
            finSum (n - 1) (fun j => if j.val + 1 = i0.val then (0 : F) else wi0xy * quarterF) := by
          rw [hcnt, ← Field.mul_assoc, Field.mul_comm wi0xy (Field.ofNat (n - 2)), Field.mul_assoc]
        rw [h1, h2', ← finSum_add, ← finSum_add]
        apply finSum_congr; intro j; dsimp only [pairBlock]
        by_cases hj : j.val + 1 = i0.val
        · simp [hj, Field.neg_zero, Field.add_zero]
        · simp only [hj, ↓reduceDIte, ↓reduceIte, Field.mul_neg, Field.neg_add, Field.neg_neg]
          rw [Field.add_assoc]
      rw [Field.sub_eq_add_neg (w0xy * halfF - wi0xy * halfF), hblk_neg]
      rw [Field.sub_eq_add_neg (w0xy * halfF), Field.sub_eq_add_neg (w0xy * halfF), Field.neg_mul]
      have hre : ∀ a1 a2 b1 b2 c1 c2 : F,
          ((a1 + -a2) + ((-b1 + b2) + c1)) + c2 = (a1 + -b1) + (-a2 + b2 + (c1 + c2)) := by
        intro a1 a2 b1 b2 c1 c2
        simp only [Field.add_assoc]
        rw [Field.add_comm (-a2) (-b1 + (b2 + (c1 + c2))),
            Field.add_assoc (-b1), Field.add_comm (b2 + (c1 + c2)) (-a2)]
      exact hre _ _ _ _ _ _
    -- Evaluate `finSum (n - 1) pairBlock` cleanly once via a single closed form!
    have hsum_pair : finSum (n - 1) pairBlock =
        if (x.val = i0.val ∧ 1 ≤ y.val ∧ y.val ≠ i0.val) ∨
           (y.val = i0.val ∧ 1 ≤ x.val ∧ x.val ≠ i0.val) then (1 : F) else 0 := by
      rw [finSum_congr hblock_eq]
      by_cases hxi : x.val = i0.val
      · by_cases hy : 1 ≤ y.val ∧ y.val ≠ i0.val
        · simp only [hxi, hy.1, hy.2, ne_eq, not_false_eq_true, and_self, true_or, ↓reduceIte]
          let y' : Fin (n - 1) := ⟨y.val - 1, by have := y.isLt; omega⟩
          refine Eq.trans (finSum_congr fun j => ?_) (finSum_ite_eq (n - 1) y' (fun _ => (1 : F)))
          by_cases hj : j = y'
          · subst hj; have hne : ¬ (y'.val + 1 = i0.val) := by dsimp [y']; omega
            have heq : y.val = y'.val + 1 := by dsimp [y']; omega
            simp [hne, heq]
          · have hne : ¬ (y.val = j.val + 1) := fun h => hj (Fin.ext (by dsimp [y']; omega))
            by_cases hj0 : j.val + 1 = i0.val <;> simp [hj, hj0, hne]
        · have hnot : ¬ ((x.val = i0.val ∧ 1 ≤ y.val ∧ y.val ≠ i0.val) ∨
                         (y.val = i0.val ∧ 1 ≤ x.val ∧ x.val ≠ i0.val)) := by omega
          simp only [hnot, ↓reduceIte]
          rw [finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
          intro j; by_cases hj0 : j.val + 1 = i0.val
          · simp only [hj0, ↓reduceIte]
          · have hno : ¬ ((x.val = i0.val ∧ y.val = j.val + 1) ∨ (x.val = j.val + 1 ∧ y.val = i0.val)) := by omega
            simp only [hj0, hno, ↓reduceIte]
      · by_cases hyi : y.val = i0.val
        · by_cases hx : 1 ≤ x.val
          · simp only [hxi, hyi, hx, ne_eq, not_false_eq_true, and_self, or_true, ↓reduceIte]
            let x' : Fin (n - 1) := ⟨x.val - 1, by have := x.isLt; omega⟩
            refine Eq.trans (finSum_congr fun j => ?_) (finSum_ite_eq (n - 1) x' (fun _ => (1 : F)))
            by_cases hj : j = x'
            · subst hj; have hne : ¬ (x'.val + 1 = i0.val) := by dsimp [x']; omega
              have heq : x.val = x'.val + 1 := by dsimp [x']; omega
              simp [hne, heq]
            · have hne : ¬ (x.val = j.val + 1) := fun h => hj (Fin.ext (by dsimp [x']; omega))
              by_cases hj0 : j.val + 1 = i0.val <;> simp [hj, hj0, hne]
          · have hnot : ¬ ((x.val = i0.val ∧ 1 ≤ y.val ∧ y.val ≠ i0.val) ∨
                           (y.val = i0.val ∧ 1 ≤ x.val ∧ x.val ≠ i0.val)) := by omega
            simp only [hnot, ↓reduceIte]
            rw [finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
            intro j; by_cases hj0 : j.val + 1 = i0.val
            · simp only [hj0, ↓reduceIte]
            · have hno : ¬ ((x.val = i0.val ∧ y.val = j.val + 1) ∨ (x.val = j.val + 1 ∧ y.val = i0.val)) := by omega
              simp only [hj0, hno, ↓reduceIte]
        · have hnot : ¬ ((x.val = i0.val ∧ 1 ≤ y.val ∧ y.val ≠ i0.val) ∨
                         (y.val = i0.val ∧ 1 ≤ x.val ∧ x.val ≠ i0.val)) := by omega
          simp only [hnot, ↓reduceIte]
          rw [finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
          intro j; by_cases hj0 : j.val + 1 = i0.val <;> simp [hj0, hxi, hyi]
    rw [hsum_decomp, hsum_pair]
    dsimp only [w0xy, wi0xy]
    simp only [sym0SignVec_idx0, sym0SignVec_idxSingle]
    unfold sym0Tensor sym0Basis; dsimp only
    have hxi0 : (x = p.i) ↔ (x.val = 0) := ⟨fun h => by rw [h, hp], fun h => Fin.ext (by omega)⟩
    have hyi0 : (y = p.i) ↔ (y.val = 0) := ⟨fun h => by rw [h, hp], fun h => Fin.ext (by omega)⟩
    have hxj0 : (x = p.j) ↔ (x.val = i0.val) := ⟨fun h => congrArg Fin.val h, Fin.ext⟩
    have hyj0 : (y = p.j) ↔ (y.val = i0.val) := ⟨fun h => congrArg Fin.val h, Fin.ext⟩
    simp only [hxi0, hyi0, hxj0, hyj0]
    have h2h : halfF (F := F) + halfF = 1 := by
      have := two_mul_halfF h2; rw [Field.ofNat_two, Field.right_distrib, Field.one_mul] at this; exact this
    have hi00 : ¬ (i0.val = 0) := by omega
    have h0i0 : ¬ (0 = i0.val) := by omega
    by_cases hxi : x.val = i0.val <;> by_cases hyi : y.val = i0.val <;>
      by_cases hx0 : x.val = 0 <;> by_cases hy0 : y.val = 0
    all_goals first
      | omega
      | (have hx1 : 1 ≤ x.val ↔ x.val ≠ 0 := by omega
         have hy1 : 1 ≤ y.val ↔ y.val ≠ 0 := by omega
         simp [hx1, hy1, hxi, hyi, hx0, hy0, hi00, h0i0, Field.one_mul, Field.neg_mul, Field.mul_neg,
               Field.neg_neg, Field.neg_zero, Field.add_zero, Field.sub_self,
               Field.sub_eq_add_neg, h2h])
  · -- Case `1 ≤ p.i < p.j < n`: direct 4-term support + `sym0_four_term_identity`!
    have hi_pos : 1 ≤ p.i.val := by omega
    have hj_pos : 1 ≤ p.j.val := by have := p.hij; omega
    let q := shiftPair n p hp
    let k0 := idx0 n
    let ki := idxSingle n p.i hi_pos
    let kj := idxSingle n p.j hj_pos
    let kq := idxPair n q
    have h0i : k0 ≠ ki := (idxSingle_ne_idx0 p.i hi_pos).symm
    have h0j : k0 ≠ kj := (idxSingle_ne_idx0 p.j hj_pos).symm
    have h0q : k0 ≠ kq := (idxPair_ne_idx0 q).symm
    have hij : ki ≠ kj := fun h => by
      have := idxSingle_inj hi_pos hj_pos h; have := congrArg Fin.val this; have := p.hij; omega
    have hiq : ki ≠ kq := (idxPair_ne_idxSingle q p.i hi_pos).symm
    have hjq : kj ≠ kq := (idxPair_ne_idxSingle q p.j hj_pos).symm
    rw [finSum_four_support h0i h0j h0q hij hiq hjq]
    · dsimp only [k0, ki, kj, kq, q]
      rw [sym0SignC_pp_0 hp, sym0SignC_pp_i hp hi_pos, sym0SignC_pp_j hp hj_pos, sym0SignC_pp_q hp]
      unfold shiftPair
      exact sym0_four_term_identity h2 p.i p.j hi_pos hj_pos p.hij x y
    · intro k hk0 hki hkj hkq
      rw [sym0SignC_pp_other hp k (fun h => hk0 (Fin.ext h)) (fun h => hki (Fin.ext h))
            (fun h => hkj (Fin.ext h)) hkq, Field.mul_zero]

/-- **THEOREM 3 (`sym0_exact_rank_char_ne_two`; explicit `ℤ[1/4]` witness for Liu `hexagon:2611.01113v1` Thm. 1.2 at `k = 2`):**
Over EVERY field `F` with `char F ≠ 2` and EVERY `n ≥ 2`,
the exact ordinary tensor rank of `T_{sym0, n}` is `C(n, 2) + 1`. -/
theorem sym0_exact_rank_char_ne_two (h2 : Field.CharNeTwo F) (n : Nat) (hn : 2 ≤ n) :
    HasTensorRank n (sym0Tensor (F := F) n) (choose2 n + 1) ∧
    ∀ r, HasTensorRank n (sym0Tensor (F := F) n) r → choose2 n + 1 ≤ r :=
  ⟨sym0_rank_ub_char_ne_two h2 n hn, fun r h => sym0_rank_lb_choose2_plus_one n r hn h⟩

/-- **THEOREM 4 (`sym0_exact_rank_char_eq_two`):**
Over EVERY field `F` with `char F = 2` and EVERY `n ≥ 2`,
the exact ordinary tensor rank of `T_{sym0, n}` jumps up to `C(n, 2) + n - 1`! -/
theorem sym0_exact_rank_char_eq_two (h2 : Field.CharEqTwo F) (n : Nat) (hn : 2 ≤ n) :
    HasTensorRank n (sym0Tensor (F := F) n) (choose2 n + n - 1) ∧
    ∀ r, HasTensorRank n (sym0Tensor (F := F) n) r → choose2 n + n - 1 ≤ r := by
  rw [← wedgeTensor_eq_sym0Tensor_of_charEqTwo h2 n]
  exact wedge_exact_rank_all_fields n hn

end Sym0AndChar2

end DualDichotomy
