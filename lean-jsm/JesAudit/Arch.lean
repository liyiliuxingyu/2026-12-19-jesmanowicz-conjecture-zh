import JesAudit.Local

namespace JesAudit
open Real
set_option maxHeartbeats 800000

/-- Positive real cubic root for the archimedean correction, x = beta^(1/3). -/
structure Arch (β x Z : ℝ) : Prop where
  x0 : 0 ≤ x
  xpos : x^3 = β
  z1 : 1 < Z
  root : Z^3 = 3*x^2*Z + 4 - 2*β

theorem archBound {β x Z h v : ℝ} (H : Arch β x Z)
    (hh : 0 ≤ h) (hv : h ≤ v) (hb : β < h^3)
    (hhv : 3*h^2*v + 4 - 2*h^3 < v^3) : Z < v := by
  have hx := H.x0
  have ha : x ≤ h := by
    by_contra! bad
    have ht : h^3 ≤ x^3 := by gcongr
    linarith [H.xpos]
  by_contra! bad
  have step : 0 ≤ 3*v*(h+x) - 2*(h^2 + h*x + x^2) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hv) (add_nonneg hh hx),
      mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ h+2*x by linarith)]
  have prod : 0 ≤ Z^2+Z*v+v^2-3*x^2 := by
    have vx : x ≤ v := ha.trans hv
    have zx := vx.trans bad
    have h₁ : x^2 ≤ v^2 := by gcongr
    have h₂ : x^2 ≤ Z^2 := by gcongr
    have h₃ : x*x ≤ Z*v := mul_le_mul zx vx hx (by linarith)
    nlinarith
  linarith [H.root,H.xpos,mul_nonneg (sub_nonneg.mpr ha) step,
    mul_nonneg (sub_nonneg.mpr bad) prod]

theorem ordinaryArch {β x Z : ℝ} (H : Arch β x Z) (hb : β ≤ 1/5) :
    log Z / 2 < 0.287 := by
  have hz : Z < 1.76 := archBound (h:=0.59) H (by norm_num) (by norm_num)
    (by linarith) (by norm_num)
  have hi := log_le_log (show 0 < Z by linarith [H.z1]) hz.le
  have he : log (1.76:ℝ) = log 2 + log 0.88 := by
    rw [← log_mul (by norm_num) (by norm_num)]
    norm_num
  linarith [he, log_two_lt_d9, log_le_sub_one_of_pos (by norm_num : (0:ℝ)<0.88)]

theorem tightArch {β x Z : ℝ} (H : Arch β x Z) (hb : β ≤ 1/5^8) :
    log Z / 2 < 0.232 := by
  have hz : Z < 1.589 := archBound (h:=0.05) H (by norm_num) (by norm_num)
    (by linarith) (by norm_num)
  have hi := log_le_log (show 0 < Z by linarith [H.z1]) hz.le
  have hh := log_le_sub_one_of_pos (by norm_num : 0 < (1.589:ℝ)^3/2^2)
  rw [log_div (by norm_num) (by norm_num), log_pow, log_pow] at hh
  push_cast at hh
  linarith [log_two_lt_d9]

theorem logRatioBound {β R : ℝ} (hb : β < 1) (hr : 1 ≤ (1-β)*(1+R)) :
    -R ≤ log (1-β) := by
  have h : (1-β)⁻¹ ≤ 1+R := (inv_le_iff_one_le_mul₀ (by linarith : 0 < 1-β)).mpr (by rwa [mul_comm])
  linarith [one_sub_inv_le_log_of_pos (by linarith : 0 < 1-β)]

noncomputable def rhs (zlog Z : ℝ) :=
  zlog/6 + log Z/2 + log 3/4 - 0.256040

theorem first_bound {β x Z L D : ℝ} (H : Arch β x Z) (hb : β ≤ 1/5)
    (spec : s₀*L + t*(L + log (1-β)) - D + 0.20*log 2 - ell*log 3 < rhs L Z) :
    (s₀+t-1/6)*L < 0.280 + D := by
  have h := logRatioBound (β:=β) (R:=1/4) (by linarith) (by linarith)
  unfold rhs s₀ t ell at spec
  unfold s₀ t
  linarith [ordinaryArch H hb, log_two_gt_d9, log_three_lt_d9]

theorem last_bound {β x Z L D : ℝ} (H : Arch β x Z) (hb : β ≤ 1/5^8)
    (spec : s₁*(L + log (1-β)) + t*L - D + 0.293*log 2 - ell*log 3 < rhs L Z) :
    (s₁+t-1/6)*L < 0.147 + D := by
  have h := logRatioBound (β:=β) (R:=0.001) (by linarith) (by linarith)
  unfold rhs s₁ t ell at spec
  unfold s₁ t
  linarith [tightArch H hb, log_two_gt_d9, log_three_lt_d9]

theorem tight_coefficient : 9*(s₁+t-1/6)-r₀ = 37673/3900000 := by
  norm_num [s₁,t,r₀]

theorem no_multiple {z c u d : ℝ} (hz : 9 ≤ z) (hd : 8*log 2 ≤ d)
    (hc : log 5 ≤ c) (hu : u+d ≤ c)
    (h : (s₀+t-1/6)*(z*c) < 0.280 + (r₀*u+0.04*d)) : False := by
  have g := mul_le_mul_of_nonneg_right hz (show 0 ≤ c by linarith [log_five_gt_d9])
  unfold s₀ t r₀ at h
  linarith [log_two_gt_d9, log_five_gt_d9]

theorem other_range {z c u d k : ℝ} (hz : 9 ≤ z) (hc : log 5 ≤ c)
    (hu : u+d ≤ c) (hu0 : 0 ≤ u) (hd : 0 ≤ d) (hk : k ≤ 0.247) (hk9 : z < 10 → k ≤ 0.13)
    (h : (s₀+t-1/6)*(z*c) < 0.280 + (0.13*u+k*d)) :
    z < 15 ∧ c < 11*log 2 := by
  have g : 0 ≤ c := by linarith [log_five_gt_d9]
  unfold s₀ t at h
  have hkd := mul_le_mul_of_nonneg_right hk hd
  have big : 10 ≤ z → 0.13*u + k*d ≤ 0.247*c := by
    intro _
    -- u is nonnegative for logarithms of positive integers.
    have := mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ) ≤ 0.13)
    linarith
  constructor
  · by_contra! hbad
    linarith [big (by linarith), mul_le_mul_of_nonneg_right hbad g, log_five_gt_d9]
  · by_cases hz' : 10 ≤ z
    · linarith [big hz',mul_le_mul_of_nonneg_right hz' g, log_two_gt_d9]
    · linarith [mul_le_mul_of_nonneg_right hz g,
        mul_le_mul_of_nonneg_right (hk9 (by linarith)) hd, log_two_gt_d9]

theorem unit_range {z c u : ℝ} (hz : 9 ≤ z) (hc : log 5 ≤ c) (hu : u ≤ c)
    (h : (s₁+t-1/6)*(z*c) < 0.147 + r₀*u) :
    z < 12 ∧ c < 23*log 2 := by
  have g : 0 ≤ c := by linarith [log_five_gt_d9]
  unfold s₁ t r₀ at h
  constructor
  · by_contra! hbad
    linarith [mul_le_mul_of_nonneg_right hbad g, log_five_gt_d9]
  · linarith [mul_le_mul_of_nonneg_right hz g, log_two_gt_d9]

end JesAudit
