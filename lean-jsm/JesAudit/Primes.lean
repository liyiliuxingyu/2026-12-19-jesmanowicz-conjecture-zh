import JesAudit.Arch
import Mathlib.Data.Nat.Factorization.Basic

namespace JesAudit
open Real Finset
noncomputable section
set_option maxHeartbeats 1200000

def total (n : ℕ) (g : ℕ → ℝ) := ∑ p ∈ n.primeFactors, g p * log p
def val (n p : ℕ) : ℝ := n.factorization p
def oneAt (n p : ℕ) (K : ℝ) := if p ∣ n then K*log p else 0
def adj (n : ℕ) (B : ℝ) := oneAt n 2 B - oneAt n 3 ell

theorem weighted {n : ℕ} (hn : 0 < n) :
    total n (val n) = log n := by
  have he : (n:ℝ) = ∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hn.ne'
  have hp : ∀ p ∈ n.primeFactors, (p:ℝ)^n.factorization p ≠ 0 := by
    intro p h
    have h0 := (Nat.prime_of_mem_primeFactors h).pos
    positivity
  have hl := congrArg Real.log he
  rw [Real.log_prod hp] at hl
  simp only [Real.log_pow] at hl
  exact hl.symm

theorem total_congr {m n : ℕ} (h : m.primeFactors = n.primeFactors) (g : ℕ → ℝ) :
    total m g = total n g := by
  simp only [total,h]

theorem linear_total {n : ℕ} (hn : 0 < n) (K : ℝ) :
    total n (fun p => K*val n p) = K*log n := by
  rw [← weighted hn]
  simp only [total,Finset.mul_sum,mul_assoc]

theorem at_total {n p : ℕ} (hn : 0 < n) (hp : Nat.Prime p) (K : ℝ) :
    total n (fun q => if q=p then K else 0) = oneAt n p K := by
  unfold total oneAt
  simp only [ite_mul,zero_mul]
  rw [Finset.sum_ite_eq']
  simp [Nat.mem_primeFactors,hp,hn.ne']

theorem total_monotone {n : ℕ} {f g : ℕ → ℝ}
    (h : ∀ p ∈ n.primeFactors, f p ≤ g p) : total n f ≤ total n g := by
  refine Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (h p hp) ?_
  exact Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le)

theorem total_adj {n : ℕ} (hn : 0 < n) (B : ℝ) {f g : ℕ → ℝ}
    (h : ∀ p ∈ n.primeFactors,
      f p + (if p=2 then B else 0) - (if p=3 then ell else 0) ≤ g p) :
    total n f + adj n B ≤ total n g := by
  have hi := total_monotone (n:=n)
    (f:=fun p => f p + (if p=2 then B else 0) - (if p=3 then ell else 0)) (g:=g) h
  unfold adj
  rw [← at_total hn Nat.prime_two,← at_total hn Nat.prime_three]
  simp only [total,add_mul,sub_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib] at hi ⊢
  linarith

theorem adj_add {a b : ℕ} (h : a.Coprime b) (B : ℝ) :
    adj a B + adj b B = adj (a*b) B := by
  have hh (p : ℕ) (hp : Nat.Prime p) (K : ℝ) :
      oneAt a p K + oneAt b p K = oneAt (a*b) p K := by
    have sep (ha : p ∣ a) (hb : p ∣ b) := hp.not_dvd_one
      (h.gcd_eq_one ▸ Nat.dvd_gcd ha hb)
    simp only [oneAt,hp.dvd_mul]
    by_cases ha : p ∣ a
    · have hb : ¬p ∣ b := sep ha
      simp [ha,hb]
    · simp [ha]
  unfold adj
  rw [← hh _ Nat.prime_two, ← hh _ Nat.prime_three]
  ring

theorem adj_all {n : ℕ} (h2 : 2 ∣ n) (h3 : 3 ∣ n) (B : ℝ) :
    adj n B = B*log 2 - ell*log 3 := by
  norm_num [adj,oneAt,h2,h3]

theorem val_one {n p : ℕ} (h : p ∈ n.primeFactors) : 1 ≤ val n p := by
  obtain ⟨hp,hp',hn⟩ := Nat.mem_primeFactors.mp h
  unfold val
  exact_mod_cast (show 1 ≤ n.factorization p from hp.factorization_pos_of_dvd hn hp')

theorem val_two {n : ℕ} (hn : 0 < n) (h : 4 ∣ n) : 2 ≤ val n 2 := by
  have h4 : 2^2 ∣ n := h
  have hs := (Nat.factorization_le_iff_dvd (by norm_num : 2^2 ≠ 0) hn.ne').mpr h4 2
  rw [Nat.prime_two.factorization_pow] at hs
  norm_num at hs
  unfold val
  exact_mod_cast hs

end
end JesAudit
