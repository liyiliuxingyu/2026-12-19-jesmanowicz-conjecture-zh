import JesAudit.Order
import JesAudit.Sieve

namespace JesAudit.Reduced
open Real
noncomputable section
set_option maxHeartbeats 1600000
variable (A : Reduced)

/-- Divisibility eliminates y and the common multiplier at once. -/
lemma divisibility : A.b^(A.z+1) ∣ A.c^A.z-A.u^A.x := by
  rw [← A.sum,Nat.add_sub_cancel_left]
  exact dvd_mul_of_dvd_right (pow_dvd_pow _ (Nat.add_le_add_left A.hh _)) _

private lemma tiny_range (py : (A.u*A.d)^2+A.b^2=A.c^2) (hx : 2 ≤ A.x)
    (hz : A.z ≤ 14) (cap : A.c < 64) : False := by
  have hp := mul_pos A.hu A.hd
  have bc := (triple_sizes hp A.hb py).2.1
  exact Sieve.obstruct A.hc cap A.eC A.c3 A.lt bc A.copB py A.hu (dvd_mul_right _ _) hp
    A.hz hz hx A.hxz A.divisibility

private lemma classification (hx : 2 ≤ A.x) (spec : A.Ordinary) (hc : 64 ≤ A.c) :
    A.z = 10 ∧ A.x = 5 ∧ A.u = 1 ∧ A.K = 0.247 := by
  have L : 6*log 2 ≤ log A.c := by
    have e := log_le_log (by norm_num : (0:ℝ) < 2^6) (by exact_mod_cast hc : (2:ℝ)^6 ≤ A.c)
    rw [log_pow] at e
    push_cast at e
    exact e
  have pos : 0 ≤ log A.c := by linarith [log_two_gt_d9]
  have h := A.ordinary_height spec
  have ne : A.x ≠ 1 := by omega
  simp only [I,ne,↓reduceIte,s₀,t] at h
  have hz := A.hz
  have k : A.z = 2*A.x := by
    by_contra hd
    simp only [K,hd,ne,↓reduceIte] at h
    linarith [log_two_gt_d9, A.leUD,mul_le_mul_of_nonneg_right A.z9 pos]
  have hk : A.K = 0.247 := by simp [K,ne,k]
  rw [hk] at h
  have z10 : A.z = 10 := by
    by_contra he
    have h12 : (12:ℝ) ≤ A.z := by exact_mod_cast (show 12 ≤ A.z by omega)
    linarith [log_two_gt_d9,A.leUD,A.u0,mul_le_mul_of_nonneg_right h12 pos]
  rw [z10] at h
  push_cast at h
  have small : A.u < 3 := by
    by_contra! e
    have lo := log_le_log (by norm_num : (0:ℝ) < 3) (by exact_mod_cast e : (3:ℝ) ≤ A.u)
    linarith [log_three_gt_d9,log_two_gt_d9,A.leUD]
  have u := A.hu
  have e := A.eU
  exact ⟨z10, by omega, by omega, hk⟩

private lemma no_even_d (spec : A.Ordinary) (hc : 64 ≤ A.c)
    (hz : A.z = 10) (hu : A.u = 1) (hk : A.K = 0.247) (hd : 2 ∣ A.d) : False := by
  have L : 6*log 2 ≤ log A.c := by
    have e := log_le_log (by norm_num : (0:ℝ) < 2^6) (by exact_mod_cast hc : (2:ℝ)^6 ≤ A.c)
    rw [log_pow] at e
    push_cast at e
    exact e
  have extra : adj A.d 0.44 = adj A.d 0.20 + 0.24*log 2 := by
    simp only [adj,oneAt,hd,↓reduceIte]
    linarith
  obtain ⟨X,Z,H,h⟩ := spec
  have hi := A.costU 0.20 (by linarith [A.I_val])
  have hr := congrArg (fun a => t*a) A.log_balance
  have hg := A.costD_aux 0.44 (.inr ⟨hk,le_rfl⟩)
  rw [extra] at hg
  have rs : (s₀+t-1/6)*(A.z * log A.c) <
      0.280 + (A.I*log A.u + A.K*log A.d - 0.24*log 2) := by
    apply first_bound H A.beta_small
    linarith only [hi,hg,A.costB,A.costC,A.corrections 0.20,hr,h]
  rw [hu,Nat.cast_one,log_one,hz,hk] at rs
  unfold s₀ t at rs
  push_cast at rs
  linarith [A.leUD,A.u0,log_two_gt_d9]

private lemma no_even_b (cap : A.c < 2^11)
    (hz : A.z = 10) (hu : A.u = 1) (hb : 2 ∣ A.b) : False := by
  have dv := A.divisibility
  rw [hu, one_pow,hz] at dv
  have d : 2^22 ∣ (A.c^2)^5 - 1^5 := by
    rw [← pow_mul,one_pow]
    exact (pow_dvd_pow_of_dvd (A.eB hb) 11).trans dv
  have hc := A.hc
  have o : 2 ∣ A.c-1 := by have := A.eC; omega
  have four : 4 ∣ A.c^2-1 := by
    have one : 2 ∣ A.c+1 := by omega
    rw [← one_pow (2:ℕ) (M:=ℕ),Nat.sq_sub_sq]
    exact Nat.mul_dvd_mul one o
  have h : 1 < A.c^2 := by nlinarith [A.hc]
  have even : 2^22 ∣ (A.c^2-1)*5 := by
    apply lift_divisor h (by decide) (by norm_num) d
    intro p hp pd
    have p2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow pd)
    subst p
    exact ⟨fun e => A.eC (Nat.prime_two.dvd_of_dvd_pow e),dvd_trans (by decide : 2 ∣ 4) four,
      fun _ => four⟩
  have co : Nat.Coprime (2^22) 5 := by decide
  have lo := Nat.le_of_dvd (Nat.sub_pos_of_lt h) (co.dvd_of_dvd_mul_right even)
  have hi := Nat.pow_lt_pow_left cap (show (2:ℕ) ≠ 0 by decide)
  omega

/-- The finite part for x ≥ 2 has no external computational premise. -/
theorem no_large_x (py : (A.u*A.d)^2+A.b^2=A.c^2)
    (hx : 2 ≤ A.x) (spec : A.Ordinary) : False := by
  obtain ⟨hz,cap⟩ := A.first_range (by omega) spec
  by_cases lt : A.c < 64
  · exact A.tiny_range py hx hz lt
  obtain ⟨z,_,u,k⟩ := A.classification hx spec (by omega)
  have h := A.has2
  rw [u,one_mul] at h
  rcases Nat.prime_two.dvd_mul.mp h with hd|hb
  · exact A.no_even_d spec (by omega) z u k hd
  · exact A.no_even_b cap z u hb

end
end JesAudit.Reduced
