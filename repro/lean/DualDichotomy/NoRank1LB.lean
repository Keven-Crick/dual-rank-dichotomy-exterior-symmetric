/-
Copyright (c) 2026 Keven Crick · SPDX-License-Identifier: Apache-2.0

Universal Characteristic-Free Rank-1-Free Matrix-Space Border-Rank Lower Bound (extending BCS 1997 Ex. 15.14 to arbitrary fields).

Proves over EVERY field `F` (finite or infinite, ANY characteristic including `char F = 2`):
1. `matrix_space_concise_border_lb`: any `m`-slice concise tensor `T : Fin a → Fin b → Fin m → F`
   has algebraic border rank `R_bar_F(T) ≥ m`.
2. `matrix_space_no_rank1_border_lb`: if in addition `1 ≤ m` and the slice span
   `span_F { T(·, ·, p) }` contains NO nonzero rank-1 matrix `u ⊗ v`, then
   `R_bar_F(T) ≥ m + 1`!
3. Immediate applications to BOTH `wedgeTensor n` (`Alt_n(F)`) and `sym0Tensor n` (`Sym_n^0(F)`,
   hollow / zero-diagonal symmetric matrices) for all `n ≥ 2` and every field `F`:
   `R_bar_F(wedge_n) ≥ C(n, 2) + 1`, `R_bar_F(T_{sym0, n}) ≥ C(n, 2) + 1`,
   `R_F(T_{sym0, n}) ≥ C(n, 2) + 1`.
-/
import WedgeRank.KoszulBorderLB

namespace DualDichotomy

open WedgeRank

section NoRank1LB
variable {F : Type} [Field F]

/-! ## Multiplication by `t^m` in `FPS F` (`fpsShiftUp`) & Minimal-Valuation Factoring -/

/-- Multiplication by `t^m` in `F[[t]]`: `(t^m · f)(d) = if d < m then 0 else f (d - m)`. -/
def fpsShiftUp (m : Nat) (f : FPS F) : FPS F :=
  fun d => if d < m then 0 else f (d - m)

theorem fpsShiftUp_zero (f : FPS F) : fpsShiftUp 0 f = f := by
  funext d; unfold fpsShiftUp; simp

theorem fpsShiftUp_add (m1 m2 : Nat) (f : FPS F) :
    fpsShiftUp m1 (fpsShiftUp m2 f) = fpsShiftUp (m1 + m2) f := by
  funext d; unfold fpsShiftUp
  by_cases h1 : d < m1
  · have h12 : d < m1 + m2 := by omega
    simp only [h1, h12, ↓reduceIte]
  · by_cases h2 : d - m1 < m2
    · have h12 : d < m1 + m2 := by omega
      simp only [h1, h2, h12, ↓reduceIte]
    · have h12 : ¬ (d < m1 + m2) := by omega
      have hsub : d - m1 - m2 = d - (m1 + m2) := by omega
      simp only [h1, h2, h12, ↓reduceIte, hsub]

theorem fpsShiftUp_shift_cancel (m : Nat) (f : FPS F) (hlo : ∀ d < m, f d = 0) :
    fpsShiftUp m (fpsShift m f) = f := by
  funext d; unfold fpsShiftUp fpsShift
  by_cases hd : d < m
  · simp only [hd, ↓reduceIte]; exact (hlo d hd).symm
  · simp only [hd, ↓reduceIte]; exact congrArg f (by omega)

theorem fpsMul_shiftUp_left (m : Nat) (f g : FPS F) :
    fpsMul (fpsShiftUp m f) g = fpsShiftUp m (fpsMul f g) := by
  funext d
  have hlo : ∀ t < m, fpsShiftUp m f t = 0 := fun t ht => by unfold fpsShiftUp; simp [ht]
  have hsh := fpsMul_shift_zero m (fpsShiftUp m f) g hlo
  have hsf : fpsShift m (fpsShiftUp m f) = f := by
    funext t; unfold fpsShift fpsShiftUp
    have hnot : ¬ (t + m < m) := by omega
    simp only [hnot, Nat.add_sub_cancel, ↓reduceIte]
  unfold fpsShiftUp
  by_cases hd : d < m
  · simp only [hd, ↓reduceIte]; exact hsh.1 d hd
  · simp only [hd, ↓reduceIte]
    have h2 := hsh.2 (d - m)
    rw [hsf] at h2
    have heq : d - m + m = d := by omega
    rw [heq] at h2; exact h2

theorem fpsMul_shiftUp_right (m : Nat) (f g : FPS F) :
    fpsMul f (fpsShiftUp m g) = fpsShiftUp m (fpsMul f g) := by
  funext d
  rw [fpsMul_comm, fpsMul_shiftUp_left]
  unfold fpsShiftUp
  by_cases hd : d < m
  · simp only [hd, ↓reduceIte]
  · simp only [hd, ↓reduceIte]; exact fpsMul_comm g f (d - m)

/-- Factor out the minimal `t`-valuation of any nonzero vector of formal power series. -/
theorem fps_factor_valuation {a : Nat} (f : Fin a → FPS F) (hne : ∃ x d, f x d ≠ 0) :
    ∃ (v : Nat) (g : Fin a → FPS F),
      (∃ x, g x 0 ≠ 0) ∧ ∀ x, f x = fpsShiftUp v (g x) := by
  have hex : ∃ d, ∃ x, f x d ≠ 0 := by rcases hne with ⟨x, d, h⟩; exact ⟨d, x, h⟩
  obtain ⟨v, ⟨x0, hx0⟩, hmin⟩ := nat_exists_min (fun d => ∃ x, f x d ≠ 0) hex
  refine ⟨v, fun x => fpsShift v (f x), ⟨x0, ?_⟩, fun x => ?_⟩
  · unfold fpsShift; dsimp only; rw [Nat.zero_add]; exact hx0
  · symm; apply fpsShiftUp_shift_cancel
    intro d hd; apply Classical.byContradiction; intro hne'; exact hmin d hd ⟨x, hne'⟩

/-- If `w · r` vanishes for all degrees `< D` and `r 0 ≠ 0`, then `w` vanishes for all degrees `< D`. -/
theorem fps_vanish_lt_of_mul_vanish {D : Nat} (w r : FPS F) (hr0 : r 0 ≠ 0)
    (hvan : ∀ d < D, fpsMul w r d = 0) : ∀ d < D, w d = 0 := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro hd
    have hmul := hvan d hd
    unfold fpsMul at hmul
    rw [finSum_succ d] at hmul
    have hprev : finSum d (fun i : Fin d => w i.castSucc.val * r (d - i.castSucc.val)) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
      intro i
      have hi : i.castSucc.val < d := i.isLt
      rw [ih i.castSucc.val hi (Nat.lt_trans hi hd), Field.zero_mul]
    rw [hprev, Field.zero_add, Nat.sub_self] at hmul
    rcases Field.mul_eq_zero hmul with hw | hr
    · exact hw
    · exact absurd hr hr0

/-! ## General `a × b × m` Algebraic Border Rank & Universal Lower Bounds -/

def fpsTensorEvalM (a b m r : Nat)
    (A : Fin r → Fin a → FPS F) (B : Fin r → Fin b → FPS F) (C : Fin r → Fin m → FPS F)
    (x : Fin a) (y : Fin b) (p : Fin m) : FPS F :=
  fun d => finSum r (fun k => fpsMul (fpsMul (A k x) (B k y)) (C k p) d)

def HasBorderRankM {a b m : Nat} (T : Fin a → Fin b → Fin m → F) (r : Nat) : Prop :=
  ∃ (D : Nat) (A : Fin r → Fin a → FPS F) (B : Fin r → Fin b → FPS F) (C : Fin r → Fin m → FPS F),
    (∀ x y p d, d < D → fpsTensorEvalM a b m r A B C x y p d = 0) ∧
    (∀ x y p, fpsTensorEvalM a b m r A B C x y p D = T x y p)

/-- Convert `HasBorderRank n T r` (`Pair n` mode-C) into `HasBorderRankM` (`Fin (choose2 n)` mode-C). -/
theorem hasBorderRankM_of_hasBorderRank {n r : Nat} {T : Fin n → Fin n → Pair n → F}
    (h : HasBorderRank n T r) :
    HasBorderRankM (fun x y p => T x y (finToPair n p)) r := by
  rcases h with ⟨D, A, B, C, hlo, hhi⟩
  exact ⟨D, A, B, fun k p => C k (finToPair n p),
    fun x y p d hd => hlo x y (finToPair n p) d hd,
    fun x y p => hhi x y (finToPair n p)⟩

/-- **Conciseness Lower Bound over `F[[t]]` (`matrix_space_concise_border_lb`):**
Over EVERY field `F` (arbitrary characteristic), if the `m` slices of `T : Fin a → Fin b → Fin m → F`
are linearly independent over `F`, then any `F[[t]]` border-rank-`r` decomposition satisfies `m ≤ r`. -/
theorem matrix_space_concise_border_lb {a b m r : Nat} {T : Fin a → Fin b → Fin m → F}
    (hlin : ∀ α : Fin m → F, (∀ x y, finSum m (fun p => α p * T x y p) = 0) → ∀ p, α p = 0)
    (hBR : HasBorderRankM T r) : m ≤ r := by
  apply Classical.byContradiction; intro hlt
  have hrm : r < m := by omega
  rcases hBR with ⟨D, A, B, C, hlo, hhi⟩
  obtain ⟨u, ⟨p0, hp0⟩, hCu⟩ := fps_exists_nonzero_kernel r m hrm C
  have hlin0 : ∀ x y, finSum m (fun p => u p 0 * T x y p) = 0 := by
    intro x y
    have hsum_zero : finSum m (fun p => fpsMul (fpsTensorEvalM a b m r A B C x y p) (u p) D) = 0 := by
      have hexp : ∀ p : Fin m,
          fpsMul (fpsTensorEvalM a b m r A B C x y p) (u p) D =
          finSum r (fun k => fpsMul (fpsMul (A k x) (B k y)) (fpsMul (C k p) (u p)) D) := by
        intro p
        unfold fpsTensorEvalM
        rw [fpsMul_finSum_left]
        apply finSum_congr; intro k; exact fpsMul_assoc _ _ _ D
      rw [finSum_congr hexp, finSum_swap m r]
      rw [finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
      intro k
      rw [← fpsMul_finSum_right]
      have hz : (fun d => finSum m (fun p => fpsMul (C k p) (u p) d)) = fpsZero :=
        funext fun d => hCu k d
      rw [hz, fpsMul_zero]
    have hterm : ∀ p : Fin m,
        fpsMul (fpsTensorEvalM a b m r A B C x y p) (u p) D = u p 0 * T x y p := by
      intro p
      have hsh := (fpsMul_shift_zero D (fpsTensorEvalM a b m r A B C x y p) (u p) (hlo x y p)).2 0
      rw [Nat.zero_add] at hsh
      rw [hsh]; unfold fpsMul fpsShift
      rw [finSum_succ 0]; unfold finSum; rw [Field.zero_add]; dsimp only
      rw [Nat.sub_zero, Nat.zero_add, hhi x y p, Field.mul_comm]
    rw [finSum_congr hterm] at hsum_zero
    exact hsum_zero
  exact hp0 (hlin (fun p => u p 0) hlin0 p0)

/-- **Universal Characteristic-Free Rank-1-Free Matrix-Space Border-Rank Lower Bound (`matrix_space_no_rank1_border_lb`):**
Over EVERY field `F` (finite or infinite, ANY characteristic including `char F = 2`),
if `1 ≤ m`, the `m` slices of `T : Fin a → Fin b → Fin m → F` are linearly independent over `F`,
AND no nonzero rank-1 matrix `u ⊗ v` lies in `span_F { T(·, ·, p) }`, then
`HasBorderRankM T r → m + 1 ≤ r`! -/
theorem matrix_space_no_rank1_border_lb {a b m r : Nat} (hm : 1 ≤ m)
    {T : Fin a → Fin b → Fin m → F}
    (hlin : ∀ α : Fin m → F, (∀ x y, finSum m (fun p => α p * T x y p) = 0) → ∀ p, α p = 0)
    (hno1 : ∀ (u : Fin a → F) (v : Fin b → F) (α : Fin m → F),
      (∃ x, u x ≠ 0) → (∃ y, v y ≠ 0) →
      ¬ (∀ x y, u x * v y = finSum m (fun p => α p * T x y p)))
    (hBR : HasBorderRankM T r) : m + 1 ≤ r := by
  have hge : m ≤ r := matrix_space_concise_border_lb hlin hBR
  apply Classical.byContradiction; intro hlt
  have hrm : r = m := by omega
  subst hrm
  rcases hBR with ⟨D, A, B, C, hlo, hhi⟩
  -- Every curve `k : Fin r` must have `A k ≠ 0` and `B k ≠ 0`, otherwise dropping `k` violates `r ≤ r - 1`!
  have hAB_nz : ∀ k : Fin r, (∃ x d, A k x d ≠ 0) ∧ (∃ y d, B k y d ≠ 0) := by
    intro k
    have hdrop : (∀ x d, A k x d = 0) ∨ (∀ y d, B k y d = 0) → False := by
      intro hor
      have hr1 : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rcases hr1 with ⟨r', hr'⟩
      let k' : Fin (r' + 1) := ⟨k.val, by omega⟩
      let dropIdx : Fin r' → Fin r := fun j => ⟨(removeIdx k' j).val, by have := (removeIdx k' j).isLt; omega⟩
      have hBR' : HasBorderRankM T r' := by
        refine ⟨D, fun j => A (dropIdx j), fun j => B (dropIdx j), fun j => C (dropIdx j), ?_, ?_⟩
        · intro x y p d hd
          have h0 := hlo x y p d hd
          unfold fpsTensorEvalM at h0 ⊢
          have heq : finSum r (fun i => fpsMul (fpsMul (A i x) (B i y)) (C i p) d) =
                     finSum r' (fun j => fpsMul (fpsMul (A (dropIdx j) x) (B (dropIdx j) y)) (C (dropIdx j) p) d) := by
            have hcast : ∀ g : Fin r → F,
                finSum r g = finSum (r' + 1) (fun i => g ⟨i.val, by omega⟩) := by
              intro g; subst hr'; rfl
            rw [hcast, finSum_split_idx k']
            have hk0 : fpsMul (fpsMul (A ⟨k'.val, by omega⟩ x) (B ⟨k'.val, by omega⟩ y)) (C ⟨k'.val, by omega⟩ p) d = 0 := by
              have hkeq : (⟨k'.val, by omega⟩ : Fin r) = k := Fin.ext rfl
              rw [hkeq]
              rcases hor with hA0 | hB0
              · have h1 : A k x = fpsZero := funext (hA0 x)
                have h2 : fpsMul (A k x) (B k y) = fpsZero := funext fun t => by rw [h1, fpsZero_mul]; rfl
                rw [h2, fpsZero_mul]
              · have h1 : B k y = fpsZero := funext (hB0 y)
                have h2 : fpsMul (A k x) (B k y) = fpsZero := funext fun t => by rw [h1, fpsMul_zero]; rfl
                rw [h2, fpsZero_mul]
            rw [hk0, Field.zero_add]
          rw [← heq]; exact h0
        · intro x y p
          have h0 := hhi x y p
          unfold fpsTensorEvalM at h0 ⊢
          have heq : finSum r (fun i => fpsMul (fpsMul (A i x) (B i y)) (C i p) D) =
                     finSum r' (fun j => fpsMul (fpsMul (A (dropIdx j) x) (B (dropIdx j) y)) (C (dropIdx j) p) D) := by
            have hcast : ∀ g : Fin r → F,
                finSum r g = finSum (r' + 1) (fun i => g ⟨i.val, by omega⟩) := by
              intro g; subst hr'; rfl
            rw [hcast, finSum_split_idx k']
            have hk0 : fpsMul (fpsMul (A ⟨k'.val, by omega⟩ x) (B ⟨k'.val, by omega⟩ y)) (C ⟨k'.val, by omega⟩ p) D = 0 := by
              have hkeq : (⟨k'.val, by omega⟩ : Fin r) = k := Fin.ext rfl
              rw [hkeq]
              rcases hor with hA0 | hB0
              · have h1 : A k x = fpsZero := funext (hA0 x)
                have h2 : fpsMul (A k x) (B k y) = fpsZero := funext fun t => by rw [h1, fpsZero_mul]; rfl
                rw [h2, fpsZero_mul]
              · have h1 : B k y = fpsZero := funext (hB0 y)
                have h2 : fpsMul (A k x) (B k y) = fpsZero := funext fun t => by rw [h1, fpsMul_zero]; rfl
                rw [h2, fpsZero_mul]
            rw [hk0, Field.zero_add]
          rw [← heq]; exact h0
      have hge' := matrix_space_concise_border_lb hlin hBR'
      omega
    constructor
    · apply Classical.byContradiction; intro h; apply hdrop (Or.inl ?_)
      intro x d; apply Classical.byContradiction; intro hne; exact h ⟨x, d, hne⟩
    · apply Classical.byContradiction; intro h; apply hdrop (Or.inr ?_)
      intro y d; apply Classical.byContradiction; intro hne; exact h ⟨y, d, hne⟩
  -- Factor out minimal `t`-valuations of `A k` and `B k` for every `k : Fin r`!
  have hfacA : ∀ k : Fin r, ∃ (va : Nat) (A' : Fin a → FPS F),
      (∃ x, A' x 0 ≠ 0) ∧ ∀ x, A k x = fpsShiftUp va (A' x) :=
    fun k => fps_factor_valuation (A k) (hAB_nz k).1
  have hfacB : ∀ k : Fin r, ∃ (vb : Nat) (B' : Fin b → FPS F),
      (∃ y, B' y 0 ≠ 0) ∧ ∀ y, B k y = fpsShiftUp vb (B' y) :=
    fun k => fps_factor_valuation (B k) (hAB_nz k).2
  let va : Fin r → Nat := fun k => Classical.choose (hfacA k)
  let A' : Fin r → Fin a → FPS F := fun k => Classical.choose (Classical.choose_spec (hfacA k))
  have hA'_spec : ∀ k, (∃ x, A' k x 0 ≠ 0) ∧ ∀ x, A k x = fpsShiftUp (va k) (A' k x) :=
    fun k => Classical.choose_spec (Classical.choose_spec (hfacA k))
  let vb : Fin r → Nat := fun k => Classical.choose (hfacB k)
  let B' : Fin r → Fin b → FPS F := fun k => Classical.choose (Classical.choose_spec (hfacB k))
  have hB'_spec : ∀ k, (∃ y, B' k y 0 ≠ 0) ∧ ∀ y, B k y = fpsShiftUp (vb k) (B' k y) :=
    fun k => Classical.choose_spec (Classical.choose_spec (hfacB k))
  let C' : Fin r → Fin r → FPS F := fun k p => fpsShiftUp (va k + vb k) (C k p)
  have heval_eq : ∀ x y p, fpsTensorEvalM a b r r A B C x y p = fpsTensorEvalM a b r r A' B' C' x y p := by
    intro x y p; funext d; unfold fpsTensorEvalM; apply finSum_congr; intro k
    rw [(hA'_spec k).2 x, (hB'_spec k).2 y]
    rw [fpsMul_shiftUp_left, fpsMul_shiftUp_right, fpsShiftUp_add, fpsMul_shiftUp_left]
    dsimp only [C']; rw [fpsMul_shiftUp_right]
  -- Apply `fps_exists_nonzero_kernel` to the `r × (r + 1)` matrix `[C' | e_0]`!
  let k0 : Fin r := ⟨0, hm⟩
  let V : Fin r → Fin (r + 1) → FPS F := fun j col =>
    if h : col.val < r then C' j ⟨col.val, h⟩
    else if j = k0 then fpsOne else fpsZero
  obtain ⟨z, ⟨cz, hcz⟩, hVz⟩ := fps_exists_nonzero_kernel r (r + 1) (Nat.lt_succ_self r) V
  let u : Fin r → FPS F := fun p => z p.castSucc
  let w : FPS F := z ⟨r, Nat.lt_succ_self r⟩
  have hrel : ∀ (j : Fin r) (d : Nat),
      finSum r (fun p => fpsMul (C' j p) (u p) d) + (if j = k0 then w d else 0) = 0 := by
    intro j d
    have h0 := hVz j d
    rw [finSum_succ r] at h0
    have hfirst : finSum r (fun p : Fin r => fpsMul (V j p.castSucc) (z p.castSucc) d) =
                  finSum r (fun p : Fin r => fpsMul (C' j p) (u p) d) := by
      apply finSum_congr; intro p; dsimp only [V, u]
      have hlt : p.castSucc.val < r := p.isLt
      simp only [hlt, ↓reduceDIte]; rfl
    have hlast : fpsMul (V j ⟨r, Nat.lt_succ_self r⟩) w d = if j = k0 then w d else 0 := by
      dsimp only [V]; have hnot : ¬ (r < r) := Nat.lt_irrefl r
      simp only [hnot, ↓reduceDIte]
      by_cases hj : j = k0
      · simp only [hj, ↓reduceIte, fpsOne_mul]
      · simp only [hj, ↓reduceIte, fpsZero_mul]
    rw [hfirst, hlast] at h0; exact h0
  -- Multiply `hrel j` by `R_j(x, y) := A' j x * B' j y` and sum over `j : Fin r`!
  let R : Fin r → Fin a → Fin b → FPS F := fun j x y => fpsMul (A' j x) (B' j y)
  have hmaster : ∀ (x : Fin a) (y : Fin b) (d : Nat),
      fpsMul (R k0 x y) w d +
      finSum r (fun p => fpsMul (fpsTensorEvalM a b r r A' B' C' x y p) (u p) d) = 0 := by
    intro x y d
    have hsum0 : finSum r (fun j => fpsMul (R j x y)
        (fun t => finSum r (fun p => fpsMul (C' j p) (u p) t) + (if j = k0 then w t else 0)) d) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
      intro j
      have hz : (fun t => finSum r (fun p => fpsMul (C' j p) (u p) t) + (if j = k0 then w t else 0)) = fpsZero :=
        funext fun t => hrel j t
      rw [hz, fpsMul_zero]
    have hsplit : ∀ j : Fin r,
        fpsMul (R j x y) (fun t => finSum r (fun p => fpsMul (C' j p) (u p) t) + (if j = k0 then w t else 0)) d =
        finSum r (fun p => fpsMul (fpsMul (R j x y) (C' j p)) (u p) d) +
          (if j = k0 then fpsMul (R k0 x y) w d else 0) := by
      intro j
      change fpsMul (R j x y) (fpsAdd (fun t => finSum r (fun p => fpsMul (C' j p) (u p) t))
          (fun t => if j = k0 then w t else 0)) d = _
      rw [fpsMul_add, fpsMul_finSum_right]
      congr 1
      · apply finSum_congr; intro p; exact (fpsMul_assoc _ _ _ d).symm
      · by_cases hj : j = k0
        · subst hj; simp only [↓reduceIte]
        · simp only [hj, ↓reduceIte]
          have hz : (fun _ : Nat => (0 : F)) = fpsZero := rfl
          rw [hz, fpsMul_zero]
    rw [finSum_congr hsplit, finSum_add, finSum_ite_eq r k0 (fun _ => fpsMul (R k0 x y) w d),
        finSum_swap r r, Field.add_comm] at hsum0
    have h2 : finSum r (fun p => finSum r (fun j => fpsMul (fpsMul (R j x y) (C' j p)) (u p) d)) =
              finSum r (fun p => fpsMul (fpsTensorEvalM a b r r A' B' C' x y p) (u p) d) := by
      apply finSum_congr; intro p; unfold fpsTensorEvalM; rw [fpsMul_finSum_left]
    rw [h2] at hsum0; exact hsum0
  -- Step 1: `R k0 x0 y0 0 ≠ 0`, so `w d = 0` for all `d < D`!
  obtain ⟨x0, hx0⟩ := (hA'_spec k0).1
  obtain ⟨y0, hy0⟩ := (hB'_spec k0).1
  have hR0_ne : R k0 x0 y0 0 ≠ 0 := by
    dsimp only [R]; unfold fpsMul; rw [finSum_succ 0]; unfold finSum; rw [Field.zero_add]; dsimp only
    rw [Nat.sub_zero]; exact Field.mul_ne_zero hx0 hy0
  have hw_lo : ∀ d < D, w d = 0 := by
    apply fps_vanish_lt_of_mul_vanish w (R k0 x0 y0) hR0_ne
    intro d hd
    have hm0 := hmaster x0 y0 d
    have hS0 : finSum r (fun p => fpsMul (fpsTensorEvalM a b r r A' B' C' x0 y0 p) (u p) d) = 0 := by
      rw [finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
      intro p
      have hlo' : ∀ t < D, fpsTensorEvalM a b r r A' B' C' x0 y0 p t = 0 := by
        intro t ht; rw [← heval_eq]; exact hlo x0 y0 p t ht
      exact (fpsMul_shift_zero D _ (u p) hlo').1 d hd
    rw [hS0, Field.add_zero, fpsMul_comm] at hm0; exact hm0
  -- Step 2: Evaluate `hmaster x y D` to obtain `w D * (A' k0 x 0 * B' k0 y 0) + ∑_p u p 0 * T x y p = 0`!
  have hdegD : ∀ x y,
      w D * (A' k0 x 0 * B' k0 y 0) + finSum r (fun p => u p 0 * T x y p) = 0 := by
    intro x y
    have hmD := hmaster x y D
    have hT1 : fpsMul (R k0 x y) w D = w D * (A' k0 x 0 * B' k0 y 0) := by
      rw [fpsMul_comm]
      have hsh := (fpsMul_shift_zero D w (R k0 x y) hw_lo).2 0
      rw [Nat.zero_add] at hsh; rw [hsh]
      unfold fpsMul fpsShift; rw [finSum_succ 0]; unfold finSum; rw [Field.zero_add]; dsimp only
      rw [Nat.sub_zero, Nat.zero_add]
      dsimp only [R]; unfold fpsMul; rw [finSum_succ 0]; unfold finSum; rw [Field.zero_add]; rfl
    have hT2 : finSum r (fun p => fpsMul (fpsTensorEvalM a b r r A' B' C' x y p) (u p) D) =
               finSum r (fun p => u p 0 * T x y p) := by
      apply finSum_congr; intro p
      have hlo' : ∀ t < D, fpsTensorEvalM a b r r A' B' C' x y p t = 0 := by
        intro t ht; rw [← heval_eq]; exact hlo x y p t ht
      have hsh := (fpsMul_shift_zero D _ (u p) hlo').2 0
      rw [Nat.zero_add] at hsh; rw [hsh]
      unfold fpsMul fpsShift; rw [finSum_succ 0]; unfold finSum; rw [Field.zero_add]; dsimp only
      rw [Nat.sub_zero, Nat.zero_add, ← heval_eq, hhi x y p, Field.mul_comm]
    rw [hT1, hT2] at hmD; exact hmD
  -- Step 3: Split on `w D = 0` vs `w D ≠ 0`!
  by_cases hwD : w D = 0
  · have hu0 : ∀ p : Fin r, u p 0 = 0 := hlin (fun p => u p 0) (fun x y => by
      have h := hdegD x y; rw [hwD, Field.zero_mul, Field.zero_add] at h; exact h)
    have hw0 : w 0 = 0 := by
      by_cases hD0 : D = 0
      · subst hD0; exact hwD
      · exact hw_lo 0 (by omega)
    by_cases hlt_c : cz.val < r
    · have heq : cz = (⟨cz.val, hlt_c⟩ : Fin r).castSucc := Fin.ext rfl
      rw [heq] at hcz; exact hcz (hu0 ⟨cz.val, hlt_c⟩)
    · have heq : cz = ⟨r, Nat.lt_succ_self r⟩ := Fin.ext (by have := cz.isLt; dsimp; omega)
      rw [heq] at hcz; exact hcz hw0
  · -- `w D ≠ 0` ⇒ `A' k0 · 0 ⊗ B' k0 · 0 = ∑_p (-(Field.inv (w D) * u p 0)) * T · · p`, contradicting `hno1`!
    apply hno1 (fun x => A' k0 x 0) (fun y => B' k0 y 0) (fun p => -(Field.inv (w D) * u p 0))
      ⟨x0, hx0⟩ ⟨y0, hy0⟩
    intro x y
    have h := hdegD x y
    have hneg : w D * (A' k0 x 0 * B' k0 y 0) = -(finSum r (fun p => u p 0 * T x y p)) :=
      Field.neg_unique (by rw [Field.add_comm]; exact h)
    have hmul := congrArg (fun t => Field.inv (w D) * t) hneg
    rw [← Field.mul_assoc, Field.inv_mul_cancel hwD, Field.one_mul, Field.mul_neg,
        ← finSum_mul_left, ← finSum_neg] at hmul
    rw [hmul]; apply finSum_congr; intro p
    rw [← Field.mul_assoc, Field.neg_mul]

/-! ## Hollow (Zero-Diagonal) Symmetric Tensor `sym0Tensor` & Universal `C(n, 2) + 1` Lower Bounds -/

/-- Canonical hollow symmetric basis matrix `H_p = E_{p.i, p.j} + E_{p.j, p.i}` for `p : Pair n`. -/
def sym0Basis (n : Nat) (p : Pair n) (coord : Fin n × Fin n) : F :=
  if coord.1 = p.i ∧ coord.2 = p.j then 1
  else if coord.1 = p.j ∧ coord.2 = p.i then 1
  else 0

/-- Canonical hollow (zero-diagonal) symmetric 3-tensor `T_{sym0, n} ∈ F^n ⊗ F^n ⊗ F^{Pair n}`. -/
def sym0Tensor (n : Nat) (i j : Fin n) (p : Pair n) : F :=
  sym0Basis n p (i, j)

/-- In characteristic 2, `wedgeTensor n` and `sym0Tensor n` coincide identically! -/
theorem wedgeTensor_eq_sym0Tensor_of_charEqTwo (h2 : Field.CharEqTwo F) (n : Nat) :
    wedgeTensor (F := F) n = sym0Tensor (F := F) n := by
  funext i j p; unfold wedgeTensor altBasis sym0Tensor sym0Basis
  by_cases h1 : i = p.i ∧ j = p.j
  · rcases h1 with ⟨rfl, rfl⟩; simp
  · by_cases h2' : i = p.j ∧ j = p.i
    · rcases h2' with ⟨rfl, rfl⟩
      have hne : ¬ (p.j = p.i ∧ p.i = p.j) := fun ⟨a, _⟩ => Nat.ne_of_lt p.hij (congrArg Fin.val a).symm
      simp only [hne, and_self, ↓reduceIte]; exact Field.neg_eq_self_of_charEqTwo h2 1
    · simp only [h1, h2', ↓reduceIte]

theorem alt_slices_linIndep (n : Nat) (α : Fin (choose2 n) → F)
    (h : ∀ x y, finSum (choose2 n) (fun p => α p * wedgeTensor n x y (finToPair n p)) = 0) :
    ∀ p, α p = 0 := by
  intro q
  let pq := finToPair n q
  have hxy := h pq.i pq.j
  have hpt : ∀ p : Fin (choose2 n),
      α p * wedgeTensor n pq.i pq.j (finToPair n p) = if p = q then α p else 0 := by
    intro p
    by_cases hpq : p = q
    · subst hpq; simp only [↓reduceIte, wedgeTensor, altBasis, pq, and_self, Field.mul_one]
    · simp only [hpq, ↓reduceIte]; unfold wedgeTensor altBasis
      have h1 : ¬ (pq.i = (finToPair n p).i ∧ pq.j = (finToPair n p).j) := by
        intro ⟨ha, hb⟩
        have heq : finToPair n q = finToPair n p := Pair.ext_val ha hb
        have := congrArg pairToFin heq
        rw [pairToFin_finToPair, pairToFin_finToPair] at this
        exact hpq this.symm
      have h2 : ¬ (pq.i = (finToPair n p).j ∧ pq.j = (finToPair n p).i) := by
        intro ⟨ha, hb⟩
        have hlt1 := pq.hij; have hlt2 := (finToPair n p).hij
        have hia := congrArg Fin.val ha; have hjb := congrArg Fin.val hb; omega
      simp only [h1, h2, ↓reduceIte, Field.mul_zero]
  rw [finSum_congr hpt, finSum_ite_eq] at hxy; exact hxy

theorem sym0_slices_linIndep (n : Nat) (α : Fin (choose2 n) → F)
    (h : ∀ x y, finSum (choose2 n) (fun p => α p * sym0Tensor n x y (finToPair n p)) = 0) :
    ∀ p, α p = 0 := by
  intro q
  let pq := finToPair n q
  have hxy := h pq.i pq.j
  have hpt : ∀ p : Fin (choose2 n),
      α p * sym0Tensor n pq.i pq.j (finToPair n p) = if p = q then α p else 0 := by
    intro p
    by_cases hpq : p = q
    · subst hpq; simp only [↓reduceIte, sym0Tensor, sym0Basis, pq, and_self, Field.mul_one]
    · simp only [hpq, ↓reduceIte]; unfold sym0Tensor sym0Basis
      have h1 : ¬ (pq.i = (finToPair n p).i ∧ pq.j = (finToPair n p).j) := by
        intro ⟨ha, hb⟩
        have heq : finToPair n q = finToPair n p := Pair.ext_val ha hb
        have := congrArg pairToFin heq
        rw [pairToFin_finToPair, pairToFin_finToPair] at this
        exact hpq this.symm
      have h2 : ¬ (pq.i = (finToPair n p).j ∧ pq.j = (finToPair n p).i) := by
        intro ⟨ha, hb⟩
        have hlt1 := pq.hij; have hlt2 := (finToPair n p).hij
        have hia := congrArg Fin.val ha; have hjb := congrArg Fin.val hb; omega
      simp only [h1, h2, ↓reduceIte, Field.mul_zero]
  rw [finSum_congr hpt, finSum_ite_eq] at hxy; exact hxy

/-- Characteristic-free obstruction: NO nonzero rank-1 matrix lies in `Alt_n(F)`! -/
theorem alt_no_rank1_in_span (n : Nat) (u v : Fin n → F) (α : Fin (choose2 n) → F)
    (hu : ∃ x, u x ≠ 0) (hv : ∃ y, v y ≠ 0) :
    ¬ (∀ x y, u x * v y = finSum (choose2 n) (fun p => α p * wedgeTensor n x y (finToPair n p))) := by
  intro heq
  obtain ⟨x0, hx0⟩ := hu
  obtain ⟨y0, hy0⟩ := hv
  have hdiag : ∀ i : Fin n, u i * v i = 0 := by
    intro i; rw [heq i i]
    rw [finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
    intro p; unfold wedgeTensor; rw [(altBasis_isAlt n (finToPair n p)).1 i, Field.mul_zero]
  have hvx0 : v x0 = 0 := by
    rcases Field.mul_eq_zero (hdiag x0) with h | h
    · exact absurd h hx0
    · exact h
  have huy0 : u y0 = 0 := by
    rcases Field.mul_eq_zero (hdiag y0) with h | h
    · exact h
    · exact absurd h hy0
  have hsym : u x0 * v y0 + u y0 * v x0 = 0 := by
    rw [heq x0 y0, heq y0 x0, ← finSum_add]
    rw [finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
    intro p
    have hskew := (altBasis_isAlt (F := F) n (finToPair n p)).2 x0 y0
    change α p * altBasis n (finToPair n p) (x0, y0) + α p * altBasis n (finToPair n p) (y0, x0) = 0
    rw [hskew, Field.mul_neg, Field.add_neg_cancel]
  rw [huy0, hvx0, Field.zero_mul, Field.add_zero] at hsym
  exact Field.mul_ne_zero hx0 hy0 hsym

/-- Characteristic-free obstruction: NO nonzero rank-1 matrix lies in `Sym_n^0(F)`! -/
theorem sym0_no_rank1_in_span (n : Nat) (u v : Fin n → F) (α : Fin (choose2 n) → F)
    (hu : ∃ x, u x ≠ 0) (hv : ∃ y, v y ≠ 0) :
    ¬ (∀ x y, u x * v y = finSum (choose2 n) (fun p => α p * sym0Tensor n x y (finToPair n p))) := by
  intro heq
  obtain ⟨x0, hx0⟩ := hu
  obtain ⟨y0, hy0⟩ := hv
  have hdiag : ∀ i : Fin n, u i * v i = 0 := by
    intro i; rw [heq i i]
    rw [finSum_congr (g := fun _ => (0 : F)), finSum_const_zero]
    intro p; unfold sym0Tensor sym0Basis
    have hne : (finToPair n p).i ≠ (finToPair n p).j :=
      fun h => Nat.ne_of_lt (finToPair n p).hij (congrArg Fin.val h)
    have h1 : ¬ (i = (finToPair n p).i ∧ i = (finToPair n p).j) := fun ⟨a, b⟩ => hne (a.symm.trans b)
    have h2 : ¬ (i = (finToPair n p).j ∧ i = (finToPair n p).i) := fun ⟨a, b⟩ => hne (b.symm.trans a)
    simp only [h1, h2, ↓reduceIte, Field.mul_zero]
  have hvx0 : v x0 = 0 := by
    rcases Field.mul_eq_zero (hdiag x0) with h | h
    · exact absurd h hx0
    · exact h
  have huy0 : u y0 = 0 := by
    rcases Field.mul_eq_zero (hdiag y0) with h | h
    · exact h
    · exact absurd h hy0
  have hsym : u x0 * v y0 = u y0 * v x0 := by
    rw [heq x0 y0, heq y0 x0]; apply finSum_congr; intro p; congr 1
    unfold sym0Tensor sym0Basis
    by_cases h1 : x0 = (finToPair n p).i ∧ y0 = (finToPair n p).j
    · rcases h1 with ⟨rfl, rfl⟩
      have hne : (finToPair n p).j ≠ (finToPair n p).i :=
        fun h => Nat.ne_of_lt (finToPair n p).hij (congrArg Fin.val h).symm
      simp [hne]
    · by_cases h2 : x0 = (finToPair n p).j ∧ y0 = (finToPair n p).i
      · rcases h2 with ⟨rfl, rfl⟩; simp
      · have h1' : ¬ (y0 = (finToPair n p).i ∧ x0 = (finToPair n p).j) := fun ⟨a, b⟩ => h2 ⟨b, a⟩
        have h2' : ¬ (y0 = (finToPair n p).j ∧ x0 = (finToPair n p).i) := fun ⟨a, b⟩ => h1 ⟨b, a⟩
        simp [h1, h2, h1', h2']
  rw [huy0, hvx0, Field.zero_mul] at hsym
  exact Field.mul_ne_zero hx0 hy0 hsym

/-- **Universal Characteristic-Free Border-Rank Lower Bound for `wedge_n` (`n ≥ 2`):**
`R_bar_F(wedge_n) ≥ C(n, 2) + 1` over EVERY field `F` (including `char F = 2`). -/
theorem wedge_border_lb_choose2_plus_one (n r : Nat) (hn : 2 ≤ n)
    (hBR : HasBorderRank n (wedgeTensor (F := F) n) r) :
    choose2 n + 1 ≤ r := by
  have hm : 1 ≤ choose2 n := by
    have := choose2_mono hn; rw [choose2_two] at this; exact this
  exact matrix_space_no_rank1_border_lb hm (alt_slices_linIndep n) (alt_no_rank1_in_span n)
    (hasBorderRankM_of_hasBorderRank hBR)

/-- **Universal Characteristic-Free Border-Rank Lower Bound for `sym0Tensor n` (`n ≥ 2`):**
`R_bar_F(T_{sym0, n}) ≥ C(n, 2) + 1` over EVERY field `F` (arbitrary characteristic). -/
theorem sym0_border_lb_choose2_plus_one (n r : Nat) (hn : 2 ≤ n)
    (hBR : HasBorderRank n (sym0Tensor (F := F) n) r) :
    choose2 n + 1 ≤ r := by
  have hm : 1 ≤ choose2 n := by
    have := choose2_mono hn; rw [choose2_two] at this; exact this
  exact matrix_space_no_rank1_border_lb hm (sym0_slices_linIndep n) (sym0_no_rank1_in_span n)
    (hasBorderRankM_of_hasBorderRank hBR)

/-- **Universal Characteristic-Free Ordinary Rank Lower Bound for `sym0Tensor n` (`n ≥ 2`):**
`R_F(T_{sym0, n}) ≥ C(n, 2) + 1` over EVERY field `F`. -/
theorem sym0_rank_lb_choose2_plus_one (n r : Nat) (hn : 2 ≤ n)
    (hR : HasTensorRank n (sym0Tensor (F := F) n) r) :
    choose2 n + 1 ≤ r :=
  sym0_border_lb_choose2_plus_one n r hn (hasBorderRank_of_hasTensorRank n r _ hR)

end NoRank1LB

end DualDichotomy
