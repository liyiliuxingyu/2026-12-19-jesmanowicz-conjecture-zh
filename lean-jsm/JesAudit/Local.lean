import JesAudit.Integrals

/- Local lower bounds from isolated slots and the one pair (u,pu).
   The definitions are real formulas. Connecting them to the p-adic comparison
   is a separate, explicitly stated hypothesis in Comparison.lean. -/
namespace JesAudit
noncomputable section
open Real
set_option maxHeartbeats 1000000

def s₀ : ℝ := 0.14150
def s₁ : ℝ := 0.14246
def t : ℝ := 0.05377
def ell : ℝ := 7/78
def r₀ : ℝ := 10/39
def incS : ℝ := isolated 0 1 1 (1/2) 2 2 / 2
def incL : ℝ := isolated 1 1 1 0.34 2 (50/17) / 2
def highS : ℝ := isolated 0 5 4 2.425 (160/97) (200/97)
def highL : ℝ := isolated 1 (9/2) (7/2) 1.53 2 (50/17)
def at2S : ℝ := 10/13 * (pairedArea 3 1 (7/8) (12/7) - 7/8*S 0)
def at30 : ℝ := 10/13 * (pairedArea 16 14 8 (29/16) - 8*S 0)
def at3S : ℝ := isolated 0 (7/2) (5/2) 1.60 (25/16) (35/16) + 1/2

theorem incShort : 0.146745 < incS := by
  unfold incS
  rw [isolated_formula 0 shortIncrement.1]
  linarith [shortIncrement.2]

theorem incLong : 0.0537725 < incL := by
  unfold incL
  rw [isolated_formula 1 longIncrement.1]
  linarith [longIncrement.2]

theorem twoS : 0.79446 < at2S := by
  have hl : (0.16170:ℝ) < log (288/245) := by
    refine lt_of_lt_of_le ?_ (logTrunc (by norm_num : 1 ≤ (288/245:ℝ)))
    norm_num
  unfold at2S S
  rw [orderFourIntegral]
  rw [log_div (x:=4) (by norm_num) (by norm_num), show (4:ℝ) = 2*2 by norm_num,
     log_mul (by norm_num) (by norm_num)]
  norm_num
  linarith [Real.log_three_gt_d9,Real.log_two_lt_d9]

theorem thirty : 4.6669 < at30 := by
  have hl : (0.27310:ℝ) < log (841/640) := by
    refine lt_of_lt_of_le ?_ (logTrunc (by norm_num : 1 ≤ (841/640:ℝ)))
    norm_num
  unfold at30 S
  rw [orderThirtyIntegral]
  rw [log_div (x:=4) (by norm_num) (by norm_num), show (4:ℝ) = 2*2 by norm_num,
     log_mul (by norm_num) (by norm_num)]
  norm_num
  linarith [Real.log_three_gt_d9,Real.log_two_lt_d9]

/-- The short flag at a prime other than 2 or 3, starting at order nine. -/
def qNine (m : ℝ) : ℝ :=
  isolated 0 (9/2) (7/2) 2.15 (70/43) (90/43) + (m-9)*incS

def qTen (p : ℕ) (m : ℝ) : ℝ :=
  if p = 2 then (if 30 ≤ m then at30 + (m-30)*incS else at2S + (m-4)*incS)
  else if p = 3 then at3S + (m-10)*incS
  else highS + (m-10)*incS

theorem qNine_ok {m : ℝ} (hm : 9 ≤ m) : s₀*m ≤ qNine m := by
  unfold s₀ qNine
  rw [isolated_formula 0 short9.1]
  nlinarith [short9.2, mul_le_mul_of_nonneg_left incShort.le (sub_nonneg.mpr hm)]

theorem qTen_ok (p : ℕ) {m : ℝ} (hm : 10 ≤ m) (ht : p = 2 → 20 ≤ m) :
    s₁*m + (if p = 2 then 0.293 else 0) ≤ qTen p m := by
  unfold s₁ qTen at3S highS
  rw [isolated_formula 0 atThree.1,isolated_formula 0 short10.1]
  by_cases hp : p = 2
  · rw [ite_eq_left hp, ite_eq_left hp]
    split
    · next h => linarith [thirty,mul_le_mul_of_nonneg_left incShort.le (sub_nonneg.mpr h)]
    · linarith [ht hp, twoS, mul_le_mul_of_nonneg_left incShort.le (show 0 ≤ m-4 by linarith)]
  · rw [ite_eq_right hp, ite_eq_right hp]
    have h := mul_le_mul_of_nonneg_left incShort.le (sub_nonneg.mpr hm)
    split <;> linarith [short10.2,atThree.2]

theorem qThirty_ok (p : ℕ) {m : ℝ} (hm : 10 ≤ m) (ht : p = 2 → 30 ≤ m) :
    s₁*m + (if p = 2 then 0.393 else 0) ≤ qTen p m := by
  by_cases hp : p = 2
  · unfold s₁ qTen
    rw [ite_eq_left hp,ite_eq_left hp,ite_eq_left (ht hp)]
    linarith [ht hp,thirty,mul_le_mul_of_nonneg_left incShort.le (sub_nonneg.mpr (ht hp))]
  simpa only [ite_eq_right hp] using qTen_ok p hm (by simp [hp])

/-- Normalized zero-weight test: pair u and pu, use isolated slots elsewhere. -/

def Z2 (e f : ℝ) := zeroAtTwo e f
def Z3 (e f : ℝ) := zeroAtThree e f

lemma zThree_zero (f : ℝ) :
    Z3 0 f = 10/13 * (2/5 * J 3 0 f + 1/10 * min 0 f) :=
  integral_three_zero _ le_rfl

lemma zThree_one (f : ℝ) :
    Z3 1 f = 10/13 * (2/5 * J 3 1 f + 1/10 * min 0 f) :=
  integral_three_zero _ zero_le_one

/-- At order three the long flag at 3 has positive paired gain. -/
theorem long_three_base : Z3 1 0 = 4/39 := by
  norm_num [zThree_one,J]

/-- Order m is in the unmeasured term. The case p=2,m=1 is unused. -/
def small (p : ℕ) (m : ℝ) : ℝ :=
  if p = 2 then (if m = 2 then 0 else Z2 0 (-2/3) + 1/3)
  else if p = 3 then Z3 0 (-max (1/2) (3/2-m/3))
  else 5/13 * min 0 (m/3-1)

/-- The unconditional real inequality for the off-flag chart at three. -/
theorem zero3 (D : ℝ) (hd : 1/2 ≤ D) : Z3 0 (-D) = -5*D/13 + 4/39 := by
  unfold Z3
  rw [integral_three_zero _ (by norm_num)]
  unfold J
  rw [min_eq_right (show (2:ℝ)/3 ≥ -D+(0+1)/3 by linarith),
      min_eq_right (show (0:ℝ)/3 ≥ -D+1/3 by linarith),
      min_eq_right (show (0:ℝ) ≥ -D by linarith)]
  norm_num
  ring

theorem small_ok {m : ℝ} (p : ℕ) (hm : 1 ≤ m) (h2 : p = 2 → 2 ≤ m) :
    -(if m < 2 then r₀ else (0.13:ℝ)) - (if p = 3 then ell else 0) ≤ small p m := by
  unfold small r₀ ell
  by_cases hp : p = 2
  · subst p
    norm_num [Z2,integral_two_zero,J]
    split_ifs <;> norm_num
  rw [ite_eq_right hp]
  by_cases h3 : p = 3
  · rw [ite_eq_left h3, ite_eq_left h3, zero3 _ (le_max_left _ _)]
    rw [max_def]
    split_ifs <;> linarith
  · rw [ite_eq_right h3, ite_eq_right h3,min_def]
    split_ifs <;> linarith

theorem smallTwo {m : ℝ} (_hm : 2 ≤ m) : 0 ≤ small 2 m := by
  unfold small
  norm_num [Z2,integral_two_zero,J]
  split <;> norm_num

/-- Long flag for the contribution of the unitary divisor d.
    The order m refers to (y-z) times the exponent in n.
    The bases at two and three use one pair of frequencies each. -/
def onD (p : ℕ) (m : ℝ) : ℝ :=
  if p = 2 then
    if m = 1 then Z2 (3/2) (-1/2)
    else if m = 2 then Z2 2 0
    else Z2 (5/2) (1/2) + (m-3)*incL
  else if p = 3 then
    if m = 1 then Z3 0 (-1)
    else if m = 2 then Z3 0 (-1/2)
    else Z3 1 0 + (m-3)*incL
  else if m = 1 then -5/26 else (m-2)*incL

def onB (p : ℕ) (m : ℝ) : ℝ :=
  if p = 2 then Z2 (5/2) (1/2) + (m-3)*incL
  else if p = 3 then highL + (m-10)*incL
  else highL + (m-9)*incL

def onC (m : ℝ) : ℝ := highL + (m-9)*incL

theorem onC_ok {m : ℝ} (hm : 9 ≤ m) : t*m ≤ onC m := by
  unfold t onC highL
  rw [isolated_formula 1 long9.1]
  linarith [long9.2, mul_le_mul_of_nonneg_left incLong.le (sub_nonneg.mpr hm)]

theorem onB_ok (p : ℕ) {m : ℝ} (hm : 10 ≤ m) :
    t*m + (if p = 2 then 0.20 else 0) - (if p = 3 then ell else 0) ≤ onB p m := by
  unfold t onB highL ell
  rw [isolated_formula 1 long9.1]
  have h := mul_le_mul_of_nonneg_left incLong.le (sub_nonneg.mpr hm)
  have i := incLong
  split_ifs <;> norm_num [Z2,integral_two_zero,J] <;> linarith [long9.2]

theorem onD_ok (p : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    t*m - onD p m ≤
      (if p = 2 then (0.054:ℝ) else if m = 1 then 0.247 else 0.13)
      + (if p = 3 then ell else 0) := by
  have i := incLong
  unfold t onD ell
  by_cases e : m = 1
  · subst m
    norm_num [Z2,integral_two_zero,zThree_zero,zThree_one,J]
    split_ifs <;> norm_num
  by_cases f : m = 2
  · subst m
    norm_num [Z2,integral_two_zero,zThree_zero,zThree_one,J]
    split_ifs <;> norm_num
  have h : (3:ℝ) ≤ m := by exact_mod_cast (show 3 ≤ m by omega)
  have b := mul_le_mul_of_nonneg_left incLong.le (sub_nonneg.mpr h)
  have e1 : (m:ℝ) ≠ 1 := by linarith
  have e2 : (m:ℝ) ≠ 2 := by linarith
  simp only [e, e1,e2, ↓reduceIte]
  split_ifs <;> norm_num [Z2,integral_two_zero,zThree_zero,zThree_one,J] <;> linarith

end
end JesAudit
