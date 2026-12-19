import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

namespace JesAudit
open Real

set_option maxHeartbeats 800000

/-- The value of the isolated integral (5.2). The long flag corresponds to j = 1. -/
noncomputable def S (j : ℕ) : ℝ := log (4/3)/4 + j * log 3 / 2
noncomputable def gain (j : ℕ) (e w a b : ℝ) : ℝ :=
  10/13 * (w * (log (a*b) - log 10/2 - S j) + 2*w - w*a/2 - e/5)

/-- Domain conditions including the actual two breakpoints. -/
def Allowed (e f w a b : ℝ) : Prop :=
  0 < w ∧ w ≤ e/2 ∧ f ≤ e ∧ a = min 2 (f/w) ∧ b = e/w ∧
  1 ≤ a ∧ a ≤ 2 ∧ 2 ≤ b ∧ b ≤ 5

theorem logRatio {x : ℝ} (hx : 0 < x) (j : ℕ) :
    log x - log 10/2 - S j = log (x^4*3 / (400 * 9^j)) / 4 := by
  unfold S
  rw [log_div (by norm_num) (by norm_num), log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow, log_pow,
    show (400:ℝ) = 4 * 10^2 by norm_num, log_mul (by norm_num) (by norm_num),
    log_pow, show (9:ℝ) = 3^2 by norm_num, log_pow]
  push_cast
  ring

theorem logTrunc {r : ℝ} (hr : 1 ≤ r) :
    let t := (r-1)/(r+1)
    2*(t + t^3/3) ≤ log r := by
  let t := (r-1)/(r+1)
  have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
  have hu : t < 1 := (div_lt_one (by linarith : 0 < r+1)).mpr (by linarith)
  have he : (1+t)/(1-t) = r := by
    rw [div_eq_iff (by linarith : 1-t ≠ 0)]
    unfold t
    field_simp
    ring
  have hi := Real.sum_range_le_log_div ht hu 2
  rw [he] at hi
  norm_num [Finset.sum_range_succ] at hi
  change 2*(t+t^3/3) ≤ log r
  linarith

theorem gainAux {j : ℕ} {w e a b l : ℝ} (hp : 0 < a*b) (hw : 0 < w)
    (hl : l ≤ log ((a*b)^4*3 / (400 * 9^j))) :
    10/13*(w*(l/4)+2*w-w*a/2-e/5) ≤ gain j e w a b := by
  unfold gain
  rw [logRatio hp]
  gcongr

theorem short9 :
    Allowed (9/2) (7/2) (2.15) (70/43) (90/43) ∧
    1.27368 < gain 0 (9/2) (2.15) (70/43) (90/43) := by
  constructor
  · norm_num [Allowed, min_def]
  · have h := logTrunc (r := (((70/43:ℝ)*(90/43))^4*3/(400*9^(0:ℕ)))) (by norm_num)
    refine lt_of_lt_of_le ?_ (gainAux (by norm_num) (by norm_num) h)
    norm_num

theorem short10 :
    Allowed (5) (4) (2.425) (160/97) (200/97) ∧
    1.42467 < gain 0 (5) (2.425) (160/97) (200/97) := by
  constructor
  · norm_num [Allowed, min_def]
  · have h := logTrunc (r := (((160/97:ℝ)*(200/97))^4*3/(400*9^(0:ℕ)))) (by norm_num)
    refine lt_of_lt_of_le ?_ (gainAux (by norm_num) (by norm_num) h)
    norm_num

theorem long9 :
    Allowed (9/2) (7/2) (1.53) (2) (50/17) ∧
    0.48395 < gain 1 (9/2) (1.53) (2) (50/17) := by
  constructor
  · norm_num [Allowed, min_def]
  · have h := Real.one_sub_inv_le_log_of_pos (x := (((2:ℝ)*(50/17))^4*3/(400*9^(1:ℕ)))) (by norm_num)
    refine lt_of_lt_of_le ?_ (gainAux (by norm_num) (by norm_num) h)
    norm_num

theorem atThree :
    Allowed (7/2) (5/2) (1.60) (25/16) (35/16) ∧
    0.96871 < gain 0 (7/2) (1.60) (25/16) (35/16) := by
  constructor
  · norm_num [Allowed, min_def]
  · have h := logTrunc (r := (((25/16:ℝ)*(35/16))^4*3/(400*9^(0:ℕ)))) (by norm_num)
    refine lt_of_lt_of_le ?_ (gainAux (by norm_num) (by norm_num) h)
    norm_num

theorem longIncrement :
    Allowed (1) (1) (0.34) (2) (50/17) ∧
    0.107545 < gain 1 (1) (0.34) (2) (50/17) := by
  constructor
  · norm_num [Allowed, min_def]
  · have h := Real.one_sub_inv_le_log_of_pos (x := (((2:ℝ)*(50/17))^4*3/(400*9^(1:ℕ)))) (by norm_num)
    refine lt_of_lt_of_le ?_ (gainAux (by norm_num) (by norm_num) h)
    norm_num

theorem shortIncrement : Allowed 1 1 (1/2) 2 2 ∧ 0.29349 < gain 0 1 (1/2) 2 2 := by
  constructor
  · norm_num [Allowed]
  · unfold gain S
    rw [log_div (by norm_num) (by norm_num), show (4:ℝ) = 2*2 by norm_num,
      show (10:ℝ) = 2*5 by norm_num, log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
    norm_num
    linarith [Real.log_two_gt_d9, Real.log_three_gt_d9, Real.log_five_lt_d9]

end JesAudit
