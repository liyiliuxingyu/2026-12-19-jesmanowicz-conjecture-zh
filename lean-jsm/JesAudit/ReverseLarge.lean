import JesAudit.Comparison
import JesAudit.Normalize
import JesAudit.Triple

/- For z < min(x,y), put the smaller leg power in the unmeasured position.
   Here beta ≤ 1/2 replaces beta ≤ 1/5. -/
namespace JesAudit
open Real
noncomputable section
set_option maxHeartbeats 1400000

theorem halfArch {β X Z : ℝ} (H : Arch β X Z) (hb : β ≤ 1/2) :
    log Z / 2 < 0.313 := by
  have hz : Z < 1.87 := archBound (h:=0.79371) H (by norm_num) (by norm_num)
    (by linarith) (by norm_num)
  have hi := log_le_log (show 0 < Z by linarith [H.z1]) hz.le
  have hr : (0.06716:ℝ) < log (2/1.87) := by
    exact lt_of_lt_of_le (by norm_num) (logTrunc (by norm_num : 1 ≤ (2:ℝ)/1.87))
  rw [log_div (by norm_num) (by norm_num)] at hr
  linarith [log_two_lt_d9]

private theorem deep_small (p : ℕ) {m : ℝ} (hm : 10 ≤ m) :
    (if p=2 then (0.20:ℝ) else 0) - (if p=3 then ell else 0) ≤ small p m := by
  by_cases p2 : p=2
  · subst p
    unfold small
    norm_num [Z2,integral_two_zero,J,show m ≠ 2 by linarith]
  rw [ite_eq_right p2]
  unfold small
  rw [ite_eq_right p2]
  by_cases p3 : p=3
  · rw [ite_eq_left p3,ite_eq_left p3,max_eq_left (by linarith),zero3 _ le_rfl]
    norm_num [ell]
  rw [ite_eq_right p3,ite_eq_right p3,min_eq_left (by linarith)]
  norm_num

theorem deep_gain {a b c x z h : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 5 ≤ c)
    (hx : 10 ≤ x) (hz : 9 ≤ z) (hh : 0 < h)
    (co : a.Coprime b) (d2 : 2 ∣ a*b) (d3 : 3 ∣ a*b) :
    s₀*(z*log c) + t*((z+h:ℕ)*log b) + 0.20*log 2 - ell*log 3 ≤
      regularGain a 1 b c x z h := by
  have hs : adj a 0.20 ≤ total a (fun p => small p (x*val a p)) := by
    have lo := total_adj ha 0.20 (f:=fun _ => 0) (g:=fun p => small p (x*val a p))
    have hh' : ∀ p ∈ a.primeFactors,
        (0:ℝ) + (if p=2 then (0.20:ℝ) else 0) - (if p=3 then ell else 0) ≤
        small p (x*val a p) := by
      intro p hp
      rw [zero_add]
      exact deep_small p ((show (10:ℝ) ≤ x by exact_mod_cast hx).trans
        (le_mul_of_one_le_right (by positivity) (val_one hp)))
    simpa only [total,zero_mul,Finset.sum_const_zero,zero_add] using lo hh'
  have ht : t*((z:ℝ)+h)*log b + adj b 0.20 ≤
      total b (fun p => onB p (((z:ℝ)+h)*val b p)) := by
    rw [← linear_total hb]
    apply total_adj hb
    intro p hp
    rw [mul_assoc]
    have y : (10:ℝ) ≤ (z:ℝ)+h := by exact_mod_cast (show 10 ≤ z+h by omega)
    exact onB_ok p (y.trans (le_mul_of_one_le_right (by positivity) (val_one hp)))
  have hq : s₀*z*log c ≤ total c (fun p => qNine (z*val c p)) := by
    rw [← linear_total (show 0 < c by omega)]
    apply total_monotone
    intro p hp
    rw [mul_assoc]
    exact qNine_ok ((show (9:ℝ) ≤ z by exact_mod_cast hz).trans
      (le_mul_of_one_le_right (by positivity) (val_one hp)))
  have ad := adj_add co 0.20
  rw [adj_all d2 d3] at ad
  have vanish : total 1 (fun p => onD p (h*val 1 p)) = 0 := by simp [total]
  unfold regularGain
  rw [vanish,Nat.cast_add]
  linarith only [hs,ht,hq,ad]

private theorem contradiction_bound {β X Z L T : ℝ}
    (H : Arch β X Z) (hb : β ≤ 1/2) (hl : 9*log 5 ≤ L) (ht : L ≤ log 2+T)
    (hi : s₀*L + t*T + 0.20*log 2 - ell*log 3 < rhs L Z) : False := by
  have high : (s₀+t-1/6)*L < 0.329 := by
    unfold rhs s₀ t ell at hi
    unfold s₀ t
    linarith [halfArch H hb,log_two_gt_d9,log_three_lt_d9]
  have low : 0.414 < (s₀+t-1/6)*L := by
    unfold s₀ t
    linarith [log_five_gt_d9]
  linarith

theorem reverse_ordered (input : DihedralInput) {a b c x y z : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hz : 9 ≤ z) (zx : z < x) (zy : z < y)
    (co : a.Coprime b) (py : a^2+b^2=c^2) (eq : a^x+b^y=c^z) (le : a^x ≤ b^y) :
    False := by
  obtain ⟨_,_,_,_,_,_,hc⟩ := triple_sizes ha hb py
  have hp : 0 < c := by omega
  obtain ⟨ea,eb,eC,c3,two,three⟩ := pythagorean_primes co py
  have ee : a^x + 1^(y-z)*b^(z+(y-z)) = c^z := by
    simpa only [Nat.add_sub_of_le zy.le,one_pow,one_mul] using eq
  have smallBound : 2*a^x ≤ c^z := by omega
  obtain ⟨X,Z,H,cmp⟩ := input a 1 b c x z (y-z) ha (by decide) hb hc (by omega) hz
    (by omega) (by simp) co (by simp) ea eb eC c3 (by simpa using two) (by simpa using three)
    ee smallBound
  rw [ite_eq_right (by omega : ¬(x=1 ∧ (1:ℕ)=1))] at cmp
  have gainBound := deep_gain (h:=y-z) ha hb hc (by omega : 10 ≤ x) hz (by omega) co two three
  rw [Nat.add_sub_of_le zy.le] at gainBound
  have hβ : (a:ℝ)^x / (c:ℝ)^z ≤ 1/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
    exact_mod_cast smallBound
  have floor : 9*log 5 ≤ (z:ℝ)*log c :=
    mul_le_mul (by exact_mod_cast hz) (log_le_log (by norm_num) (by exact_mod_cast hc))
      (by linarith [log_five_gt_d9]) (by positivity)
  have bound : (z:ℝ)*log c ≤ log 2 + y*log b := by
    rw [← log_pow,← log_pow,← log_mul (by norm_num) (by positivity)]
    exact log_le_log (by positivity) (by exact_mod_cast (show c^z ≤ 2*b^y by omega))
  exact contradiction_bound H hβ floor bound (gainBound.trans_lt cmp)

theorem reverse_large (input : DihedralInput) {a b c x y z : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hz : 9 ≤ z) (zx : z < x) (zy : z < y)
    (co : a.Coprime b) (py : a^2+b^2=c^2) (eq : a^x+b^y=c^z) : False := by
  rcases le_total (a^x) (b^y) with le|le
  · exact reverse_ordered input ha hb hz zx zy co py eq le
  rw [add_comm] at py eq
  exact reverse_ordered input hb ha hz zy zx co.symm py eq le

end
end JesAudit
