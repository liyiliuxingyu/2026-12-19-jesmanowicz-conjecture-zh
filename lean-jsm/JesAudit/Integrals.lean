import JesAudit.Slots
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/- Integrate the actual pointwise profiles against du/u².
   Intervals are split at the specified breakpoints. -/
namespace JesAudit
open Real Set MeasureTheory
noncomputable section
set_option maxHeartbeats 1800000

def area (a b : ℝ) (f : ℝ → ℝ) := ∫ u in a..b, f u / u^2

theorem affine_area {a b : ℝ} {f : ℝ → ℝ} (C M : ℝ)
    (ha : 0 < a) (ab : a ≤ b) (h : ∀ u, a ≤ u → u ≤ b → f u = C + M*u) :
    area a b f = C*(1/a-1/b)+M*log (b/a) := by
  have hb := ha.trans_le ab
  have he : area a b f = ∫ u in a..b, (C+M*u)/u^2 := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ab] at hu
    simp only [h u hu.1 hu.2]
  rw [he]
  let F := fun u : ℝ => M*log u-C/u
  have hd (u : ℝ) (hu : u ∈ uIcc a b) :
      HasDerivAt F ((C+M*u)/u^2) u := by
    rw [uIcc_of_le ab] at hu
    have hp := (ha.trans_le hu.1).ne'
    have d := ((hasDerivAt_log hp).const_mul M).sub
      ((hasDerivAt_const u C).div (hasDerivAt_id' u) hp)
    convert d using 1
    field_simp
    ring
  have hi : IntervalIntegrable (fun u : ℝ => (C+M*u)/u^2) volume a b := by
    apply ContinuousOn.intervalIntegrable
    apply (continuousOn_const.add (continuousOn_const.mul continuousOn_id)).div
      (continuousOn_id.pow 2)
    intro u hu
    rw [uIcc_of_le ab] at hu
    exact pow_ne_zero 2 (ha.trans_le hu.1).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,log_div hb.ne' ha.ne']
  unfold F
  ring

def pairedArea (e f w a : ℝ) :=
  area 1 a (fun u => paired 2 e f (w*u)) +
  area a 2 (fun u => paired 2 e f (w*u)) +
  area 4 5 (fun u => I₁ e (w*u))

theorem orderThirtyIntegral :
    pairedArea 16 14 8 (29/16) = 111/20 + 4*log (841/640) := by
  unfold pairedArea
  rw [affine_area 8 4 (by norm_num) (by norm_num) (by
    intro u lo hi
    rw [pair_thirty lo,min_eq_left (by linarith)])]
  rw [affine_area (45/2) (-4) (by norm_num) (by norm_num) (by
    intro u lo hi
    rw [pair_thirty (by linarith),min_eq_right (by linarith)]
    ring)]
  rw [affine_area 16 (-4) (by norm_num) (by norm_num) (by
    intro u lo hi
    rw [upper_thirty lo]
    ring)]
  have h : log ((29/16:ℝ)/1)-log (2/(29/16))-log (5/4) = log (841/640) := by
    rw [← log_div (by norm_num) (by norm_num),← log_div (by norm_num) (by norm_num)]
    norm_num
  linarith

theorem orderFourIntegral :
    pairedArea 3 1 (7/8) (12/7) = 41/40 + 7/16*log (288/245) := by
  unfold pairedArea
  rw [affine_area (3/2) (7/16) (by norm_num) (by norm_num) (by
    intro u lo hi
    rw [show 7/8*u=7*u/8 by ring,pair_seed lo (by linarith),min_eq_left (by linarith)]
    ring)]
  rw [affine_area 3 (-7/16) (by norm_num) (by norm_num) (by
    intro u lo hi
    rw [show 7/8*u=7*u/8 by ring,pair_seed (by linarith) hi,min_eq_right (by linarith)]
    ring)]
  rw [affine_area 3 (-7/16) (by norm_num) (by norm_num) (by
    intro u lo hi
    unfold I₁
    rw [min_eq_right (by linarith)]
    ring)]
  have h : log ((12/7:ℝ)/1)-log (2/(12/7))-log (5/4) = log (288/245) := by
    rw [← log_div (by norm_num) (by norm_num),← log_div (by norm_num) (by norm_num)]
    norm_num
  linarith

/-- The two layers on [1,2] and the single layer on [2,5].
    The breakpoints a and b are the ones in Allowed. -/
def isolated (j : ℕ) (e f w a b : ℝ) :=
  10/13 * (area 1 a (fun u => I₂ e f (w*u)) + area a 2 (fun u => I₂ e f (w*u)) +
    area 2 b (fun u => I₁ e (w*u)) + area b 5 (fun u => I₁ e (w*u)) - w*S j)

theorem isolated_formula (j : ℕ) {e f w a b : ℝ} (valid : Allowed e f w a b) :
    isolated j e f w a b = gain j e w a b := by
  obtain ⟨hw,we,_,aa,bb,la,ha,lb,hb⟩ := valid
  have ap : 0 < a := by linarith
  have bp : 0 < b := by linarith
  have af : w*a ≤ f := by
    have t : a ≤ f/w := aa.trans_le (min_le_right _ _)
    rw [mul_comm]
    exact (le_div_iff₀ hw).mp t
  have be : w*b = e := by rw [mul_comm,bb,div_mul_cancel₀ _ hw.ne']
  have small (u : ℝ) (hi : u ≤ 2) : w*u ≤ e := by
    linarith [mul_le_mul_of_nonneg_left hi hw.le]
  unfold isolated
  rw [affine_area 0 w (by norm_num) la (by
    intro u lo hi
    have h := (mul_le_mul_of_nonneg_left hi hw.le).trans af
    unfold I₂
    rw [min_eq_left h,min_eq_left (by linarith [small u (hi.trans ha)]),zero_add])]
  rw [affine_area (w*a) 0 ap ha (by
    intro u lo hi
    have wm := mul_le_mul_of_nonneg_left lo hw.le
    have h : min (w*u) f = w*a := by
      rcases le_total 2 (f/w) with h|h
      · have ea := aa.trans (min_eq_left h)
        have hu : u = a := by linarith
        rw [hu,min_eq_left af]
      · have ea := aa.trans (min_eq_right h)
        have wf : w*a = f := by rw [ea,mul_comm,div_mul_cancel₀ _ hw.ne']
        rw [min_eq_right (by linarith),wf]
    unfold I₂
    rw [h,min_eq_left (by linarith [small u hi]),zero_mul,add_zero])]
  rw [affine_area 0 (w/2) (by norm_num) lb (by
    intro u lo hi
    unfold I₁
    rw [min_eq_left (by linarith [mul_le_mul_of_nonneg_left hi hw.le])]
    ring)]
  rw [affine_area e (-w/2) bp hb (by
    intro u lo hi
    unfold I₁
    rw [min_eq_right (by linarith [mul_le_mul_of_nonneg_left lo hw.le])]
    ring)]
  unfold gain
  rw [div_one,log_div bp.ne' (by norm_num),log_div (by norm_num : (5:ℝ) ≠ 0) bp.ne',
      log_mul ap.ne' bp.ne',show (10:ℝ) = 2*5 by norm_num,log_mul (by norm_num) (by norm_num)]
  rw [← be]
  field_simp
  ring

def zeroAtTwo (e f : ℝ) :=
  10/13 * area 1 2 (fun _ => paired 2 e f 0)

def zeroAtThree (e f : ℝ) :=
  10/13 * (area 1 (5/3) (fun _ => paired 3 e f 0) +
    area (5/3) 2 (fun _ => I₂ e f 0))

theorem integral_two_zero (e f : ℝ) :
    zeroAtTwo e f = 10/13 * (1/2 * J 2 e f) := by
  unfold zeroAtTwo
  rw [affine_area (J 2 e f) 0 (by norm_num) (by norm_num) (by
    intro u _ _
    simp [pair_zero])]
  ring

theorem integral_three_zero {e : ℝ} (f : ℝ) (he : 0 ≤ e) :
    zeroAtThree e f = 10/13 * (2/5 * J 3 e f + 1/10 * min 0 f) := by
  unfold zeroAtThree
  rw [affine_area (J 3 e f) 0 (by norm_num) (by norm_num) (by
    intro u _ _
    simp [pair_zero])]
  rw [affine_area (min 0 f) 0 (by norm_num) (by norm_num) (by
    intro u _ _
    unfold I₂
    rw [min_eq_left (by linarith [min_le_left (0:ℝ) f]),zero_mul,add_zero])]
  ring

end
end JesAudit
