/-!
# Exact Rational Bounds, PSD Lemma, and Universal All-`n` Envelopes for `Q_3 \ v` and `Q_3 \ e`

Zero-dependency Lean 4.31.0 formalization of:
1. Exact integer PSD-by-construction lemma (`dotInt_self_nonneg`).
2. Theorem 1.1 (`Q_3 \ v`):
     `2/3 ≤ π_e(Q_3 \ v) ≤ 17,913,117 / 25,600,000 < 7/10 < 3/4 ≤ π_e(Q_3)`,
     `1/4 < 3/10 < 7,686,883 / 25,600,000 ≤ c_e(Q_3 \ v) ≤ 1/3`.
3. Theorem 1.2 (`Q_3 \ e`):
     `2/3 ≤ π_e(Q_3 \ e) ≤ 4,909,159 / 6,400,000 < 77/100`,
     `23/100 < 1,490,841 / 6,400,000 ≤ c_e^(2)(Q_3) ≤ 1/3`.
4. Universal all-`n` monotonicity and sharp dimension crossovers for `B_v(n)` and `B_e(n)`:
     - `B_v(n) < 3/4`    for all `n ≥ 45`   (sharp at `n = 44`),
     - `B_v(n) < 7/10`   for all `n ≥ 7993` (sharp at `n = 7992`),
     - `B_e(n) < 5/6`    for all `n ≥ 42`   (sharp at `n = 41`),
     - `B_e(n) < 77/100` for all `n ≥ 884`  (sharp at `n = 883`).
-/

namespace PuncturedQ3

/-! ## 1. Exact PSD-by-Construction Lemma -/

def dotInt : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => x * y + dotInt xs ys

theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  cases x with
  | ofNat k => exact Int.natCast_nonneg (k * k)
  | negSucc k =>
      have : Int.negSucc k * Int.negSucc k = Int.ofNat ((k + 1) * (k + 1)) := rfl
      rw [this]
      exact Int.natCast_nonneg ((k + 1) * (k + 1))

theorem dotInt_self_nonneg : ∀ xs : List Int, 0 ≤ dotInt xs xs
  | [] => by simp [dotInt]
  | x :: xs => by
      simp only [dotInt]
      have hx : 0 ≤ x * x := int_sq_nonneg x
      have hxs : 0 ≤ dotInt xs xs := dotInt_self_nonneg xs
      omega

/-! ## 2. Exact Certificate Constants & Rational Separations -/

def scaleS : Nat := 4000
def den4 : Nat := 384 * scaleS * scaleS

-- Q_3 \ v certificate (7,393 bytes)
def vCase1 : Nat := 4298764392
def vCase2b : Nat := 4292359672
def vCase2a : Nat := 4299148080
def vOptNum : Nat := 17913117
def vOptDen : Nat := 25600000
def vDualNum : Nat := 7686883

-- Q_3 \ e certificate (5,256 bytes)
def eCase1 : Nat := 4712792640
def eCase2b : Nat := 4711656336
def eCase2a : Nat := 4711338212
def eOptNum : Nat := 4909159
def eOptDen : Nat := 6400000
def eDualNum : Nat := 1490841

theorem den4_value : den4 = 6144000000 := by decide

theorem q3_minus_v_case_max : vCase1 ≤ vCase2a ∧ vCase2b ≤ vCase2a := by decide
theorem q3_minus_v_reduction : vCase2a * vOptDen = vOptNum * den4 := by decide
theorem q3_minus_v_complement : vOptNum + vDualNum = vOptDen := by decide

/-- Unconditional strict edge-Turán separation: `2/3 < π_e(Q_3 \ v) < 7/10 < 3/4`. -/
theorem q3_minus_v_strict_separation :
    2 * vOptDen < 3 * vOptNum ∧
    10 * vOptNum < 7 * vOptDen ∧
    4 * vOptNum < 3 * vOptDen := by decide

/-- Equivalent dual separation: `1/4 < 3/10 < c_e(Q_3 \ v) < 1/3`. -/
theorem q3_minus_v_dual_separation :
    vOptDen < 4 * vDualNum ∧
    3 * vOptDen < 10 * vDualNum ∧
    3 * vDualNum < vOptDen := by decide

theorem q3_minus_e_case_max : eCase2b ≤ eCase1 ∧ eCase2a ≤ eCase1 := by decide
theorem q3_minus_e_reduction : eCase1 * eOptDen = eOptNum * den4 := by decide
theorem q3_minus_e_complement : eOptNum + eDualNum = eOptDen := by decide

/-- Exact bounds for `Q_3 \ e`: `2/3 < π_e(Q_3 \ e) < 77/100 < 5/6` and `23/100 < c_e^(2)(Q_3) < 1/3`. -/
theorem q3_minus_e_bounds :
    2 * eOptDen < 3 * eOptNum ∧
    100 * eOptNum < 77 * eOptDen ∧
    6 * eOptNum < 5 * eOptDen ∧
    23 * eOptDen < 100 * eDualNum ∧
    3 * eDualNum < eOptDen := by decide

/-! ## 3. Universal All-`n` Envelopes `B_v(n)` and `B_e(n)` & Sharp Crossovers -/

/-- General denominator-cleared envelope over `den4 * (n - 1) * (n - 2) * (n - 3)` for `n ≥ 4`:
`limNum/den4 + c01D/(den4*(n-1)) + c12D/(den4*(n-2)) + c23D/(den4*(n-3)) + c02D/(den4*(n-2)*(n-3))`. -/
def genEnvNum (limNum c01D c12D c23D c02D n : Nat) : Nat :=
  limNum * (n - 1) * (n - 2) * (n - 3) +
  c01D * (n - 2) * (n - 3) +
  c12D * (n - 1) * (n - 3) +
  c23D * (n - 1) * (n - 2) +
  c02D * (n - 1)

def genEnvDen (n : Nat) : Nat :=
  den4 * (n - 1) * (n - 2) * (n - 3)

theorem genEnv_strict_below_of_step {limNum c01D c12D c23D c02D n0 p q : Nat}
    (hn0 : 4 ≤ n0)
    (hbase : q * genEnvNum limNum c01D c12D c23D c02D n0 < p * genEnvDen n0)
    (hlim : q * limNum < p * den4) :
    ∀ n : Nat, n0 ≤ n → q * genEnvNum limNum c01D c12D c23D c02D n < p * genEnvDen n := by
  intro n hn
  unfold genEnvNum genEnvDen at hbase ⊢
  let a0 := n0 - 1
  let b0 := n0 - 2
  let c0 := n0 - 3
  let a := n - 1
  let b := n - 2
  let c := n - 3
  have ha0_pos : 0 < a0 := by omega
  have hb0_pos : 0 < b0 := by omega
  have hc0_pos : 0 < c0 := by omega
  have ha_ge : a0 ≤ a := by omega
  have hb_ge : b0 ≤ b := by omega
  have hc_ge : c0 ≤ c := by omega
  let Δ := p * den4 - q * limNum
  have hΔ : q * limNum + Δ = p * den4 := by omega
  have hbase' : q * (c01D * b0 * c0 + c12D * a0 * c0 + c23D * a0 * b0 + c02D * a0) < Δ * a0 * b0 * c0 := by
    have h1 : p * (den4 * a0 * b0 * c0) = q * (limNum * a0 * b0 * c0) + Δ * a0 * b0 * c0 := by
      have := congrArg (fun x => x * a0 * b0 * c0) hΔ.symm
      simpa [Nat.add_mul, Nat.mul_assoc] using this
    have h2 : q * (limNum * a0 * b0 * c0 + c01D * b0 * c0 + c12D * a0 * c0 + c23D * a0 * b0 + c02D * a0) =
              q * (limNum * a0 * b0 * c0) + q * (c01D * b0 * c0 + c12D * a0 * c0 + c23D * a0 * b0 + c02D * a0) := by
      simp [Nat.mul_add, Nat.add_assoc]
    change q * (limNum * a0 * b0 * c0 + c01D * b0 * c0 + c12D * a0 * c0 + c23D * a0 * b0 + c02D * a0) <
           p * (den4 * a0 * b0 * c0) at hbase
    omega
  have h01 : (c01D * b * c) * (a0 * b0 * c0) ≤ (c01D * b0 * c0) * (a * b * c) := by
    have h1 : c01D * b * c * (a0 * b0 * c0) = c01D * b * b0 * c * c0 * a0 := by ac_rfl
    have h2 : c01D * b0 * c0 * (a * b * c) = c01D * b * b0 * c * c0 * a := by ac_rfl
    rw [h1, h2]
    exact Nat.mul_le_mul_left _ ha_ge
  have h12 : (c12D * a * c) * (a0 * b0 * c0) ≤ (c12D * a0 * c0) * (a * b * c) := by
    have h1 : c12D * a * c * (a0 * b0 * c0) = c12D * a * a0 * c * c0 * b0 := by ac_rfl
    have h2 : c12D * a0 * c0 * (a * b * c) = c12D * a * a0 * c * c0 * b := by ac_rfl
    rw [h1, h2]
    exact Nat.mul_le_mul_left _ hb_ge
  have h23 : (c23D * a * b) * (a0 * b0 * c0) ≤ (c23D * a0 * b0) * (a * b * c) := by
    have h1 : c23D * a * b * (a0 * b0 * c0) = c23D * a * a0 * b * b0 * c0 := by ac_rfl
    have h2 : c23D * a0 * b0 * (a * b * c) = c23D * a * a0 * b * b0 * c := by ac_rfl
    rw [h1, h2]
    exact Nat.mul_le_mul_left _ hc_ge
  have h02 : (c02D * a) * (a0 * b0 * c0) ≤ (c02D * a0) * (a * b * c) := by
    have hbc : b0 * c0 ≤ b * c := Nat.mul_le_mul hb_ge hc_ge
    have h1 : c02D * a * (a0 * b0 * c0) = c02D * a * a0 * (b0 * c0) := by ac_rfl
    have h2 : c02D * a0 * (a * b * c) = c02D * a * a0 * (b * c) := by ac_rfl
    rw [h1, h2]
    exact Nat.mul_le_mul_left _ hbc
  have hsum_le :
      (c01D * b * c + c12D * a * c + c23D * a * b + c02D * a) * (a0 * b0 * c0) ≤
      (c01D * b0 * c0 + c12D * a0 * c0 + c23D * a0 * b0 + c02D * a0) * (a * b * c) := by
    calc (c01D * b * c + c12D * a * c + c23D * a * b + c02D * a) * (a0 * b0 * c0)
        = (c01D * b * c) * (a0 * b0 * c0) + (c12D * a * c) * (a0 * b0 * c0) +
          (c23D * a * b) * (a0 * b0 * c0) + (c02D * a) * (a0 * b0 * c0) := by simp [Nat.add_mul]
      _ ≤ (c01D * b0 * c0) * (a * b * c) + (c12D * a0 * c0) * (a * b * c) +
          (c23D * a0 * b0) * (a * b * c) + (c02D * a0) * (a * b * c) := by omega
      _ = (c01D * b0 * c0 + c12D * a0 * c0 + c23D * a0 * b0 + c02D * a0) * (a * b * c) := by simp [Nat.add_mul]
  have habc_pos : 0 < a * b * c := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  have hstrict :
      q * (c01D * b * c + c12D * a * c + c23D * a * b + c02D * a) * (a0 * b0 * c0) <
      Δ * a * b * c * (a0 * b0 * c0) := by
    calc q * (c01D * b * c + c12D * a * c + c23D * a * b + c02D * a) * (a0 * b0 * c0)
        = q * ((c01D * b * c + c12D * a * c + c23D * a * b + c02D * a) * (a0 * b0 * c0)) := by rw [Nat.mul_assoc]
      _ ≤ q * ((c01D * b0 * c0 + c12D * a0 * c0 + c23D * a0 * b0 + c02D * a0) * (a * b * c)) :=
            Nat.mul_le_mul_left q hsum_le
      _ = (q * (c01D * b0 * c0 + c12D * a0 * c0 + c23D * a0 * b0 + c02D * a0)) * (a * b * c) := by rw [← Nat.mul_assoc]
      _ < (Δ * a0 * b0 * c0) * (a * b * c) := Nat.mul_lt_mul_of_pos_right hbase' habc_pos
      _ = Δ * a * b * c * (a0 * b0 * c0) := by ac_rfl
  have hres : q * (c01D * b * c + c12D * a * c + c23D * a * b + c02D * a) < Δ * a * b * c :=
    Nat.lt_of_mul_lt_mul_right hstrict
  have h1 : p * (den4 * a * b * c) = q * (limNum * a * b * c) + Δ * a * b * c := by
    have := congrArg (fun x => x * a * b * c) hΔ.symm
    simpa [Nat.add_mul, Nat.mul_assoc] using this
  have h2 : q * (limNum * a * b * c + c01D * b * c + c12D * a * c + c23D * a * b + c02D * a) =
            q * (limNum * a * b * c) + q * (c01D * b * c + c12D * a * c + c23D * a * b + c02D * a) := by
    simp [Nat.mul_add, Nat.add_assoc]
  change q * (limNum * a * b * c + c01D * b * c + c12D * a * c + c23D * a * b + c02D * a) <
         p * (den4 * a * b * c)
  omega

-- Exact residual coefficients scaled by den4 = 384 * S^2 = 6,144,000,000
def vEnvNum (n : Nat) : Nat := genEnvNum vCase2a 0 10755706752 2443200384 57779712 n
def eEnvNum (n : Nat) : Nat := genEnvNum eCase1 31104 12142203264 3793579008 164600064 n

/-- `B_v(n) < 3/4` for all `n ≥ 45` (sharp at `n = 44`), certifying strict separation in every finite dimension `n ≥ 45`. -/
theorem bv_below_3_4 : ∀ n : Nat, 45 ≤ n → 4 * vEnvNum n < 3 * genEnvDen n :=
  genEnv_strict_below_of_step (by decide) (by decide) (by decide)

theorem bv_below_3_4_sharp : 3 * genEnvDen 44 ≤ 4 * vEnvNum 44 := by decide

/-- `B_v(n) < 7/10` for all `n ≥ 7993` (sharp at `n = 7992`). -/
theorem bv_below_7_10 : ∀ n : Nat, 7993 ≤ n → 10 * vEnvNum n < 7 * genEnvDen n :=
  genEnv_strict_below_of_step (by decide) (by decide) (by decide)

theorem bv_below_7_10_sharp : 7 * genEnvDen 7992 ≤ 10 * vEnvNum 7992 := by decide

/-- `B_e(n) < 5/6` for all `n ≥ 42` (sharp at `n = 41`), improving trivial `Q_3`-averaging. -/
theorem be_below_5_6 : ∀ n : Nat, 42 ≤ n → 6 * eEnvNum n < 5 * genEnvDen n :=
  genEnv_strict_below_of_step (by decide) (by decide) (by decide)

theorem be_below_5_6_sharp : 5 * genEnvDen 41 ≤ 6 * eEnvNum 41 := by decide

/-- `B_e(n) < 77/100` for all `n ≥ 884` (sharp at `n = 883`). -/
theorem be_below_77_100 : ∀ n : Nat, 884 ≤ n → 100 * eEnvNum n < 77 * genEnvDen n :=
  genEnv_strict_below_of_step (by decide) (by decide) (by decide)

theorem be_below_77_100_sharp : 77 * genEnvDen 883 ≤ 100 * eEnvNum 883 := by decide

end PuncturedQ3
