import JesAudit.Primes

/- Data after the elementary reduction. y = z + h, a = u*d.
   Only the dihedral comparison is parameterized in the large-z theorem. -/
namespace JesAudit
open Real Finset
noncomputable section
set_option maxHeartbeats 1200000

structure Reduced where
  u : ℕ
  d : ℕ
  n : ℕ
  b : ℕ
  c : ℕ
  x : ℕ
  z : ℕ
  h : ℕ
  hu : 0 < u
  hd : 0 < d
  hn : 0 < n
  hb : 0 < b
  hc : 5 ≤ c
  hx : 0 < x
  hz : 9 ≤ z
  hh : 0 < h
  hxz : x < z
  lt : u*d < c
  cop : u.Coprime d
  copB : (u*d).Coprime b
  eU : 2 ∣ u → 4 ∣ u
  eD : 2 ∣ d → 4 ∣ d
  eB : 2 ∣ b → 4 ∣ b
  eC : ¬2 ∣ c
  c3 : ¬3 ∣ c
  has2 : 2 ∣ u*d*b
  has3 : 3 ∣ u*d*b
  bal : n^(z-x) = d^x
  sum : u^x + n^h*b^(z+h) = c^z

namespace Reduced
variable (A : Reduced)

def β := (A.u:ℝ)^A.x / (A.c:ℝ)^A.z

def K : ℝ := if A.x = 1 then 0.04 else if A.z = 2*A.x then 0.247 else 0.13
def I : ℝ := if A.x = 1 then r₀ else 0.13

lemma cpos : 0 < A.c := by have := A.hc; omega
lemma leC : log 5 ≤ log A.c := log_le_log (by norm_num) (by exact_mod_cast A.hc)
lemma leUD : log A.u + log A.d ≤ log A.c := by
  have := A.hu
  have := A.hd
  rw [← log_mul (by positivity) (by positivity)]
  exact log_le_log (by positivity) (by exact_mod_cast A.lt.le)
lemma u0 : 0 ≤ log A.u := log_nonneg (by exact_mod_cast (show 1 ≤ A.u from A.hu))
lemma d0 : 0 ≤ log A.d := log_nonneg (by exact_mod_cast (show 1 ≤ A.d from A.hd))

lemma leUC : (A.u:ℝ) ≤ A.c := by
  exact_mod_cast (Nat.le_mul_of_pos_right _ A.hd).trans A.lt.le

lemma beta_small : A.β ≤ 1/5 := by
  have hl := A.leUC
  have hc : (5:ℝ) ≤ A.c := by exact_mod_cast A.hc
  have hc' : 1 ≤ (A.c:ℝ) := by linarith
  have h1 : (A.u:ℝ)^A.x ≤ (A.c:ℝ)^A.x := by gcongr
  have h2 : (A.c:ℝ)^(A.x+1) ≤ (A.c:ℝ)^A.z :=
    pow_le_pow_right₀ hc' A.hxz
  unfold β
  rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  rw [pow_succ] at h2
  refine le_trans ?_ h2
  gcongr

lemma beta_tiny (hx : A.x = 1) : A.β ≤ 1/5^8 := by
  have hc : (5:ℝ) ≤ A.c := by exact_mod_cast A.hc
  have h1 : (A.c:ℝ)^9 ≤ (A.c:ℝ)^A.z := pow_le_pow_right₀ (by linarith) A.hz
  unfold β
  rw [hx,pow_one,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  apply le_trans _ h1
  rw [show (9:ℕ) = 8+1 from rfl, pow_succ (A.c:ℝ) 8, mul_comm]
  have := A.leUC
  gcongr

lemma log_balance :
    A.h * log A.n + ((A.z:ℝ)+A.h) * log A.b =
    (A.z:ℝ) * log A.c + log (1-A.β) := by
  have := A.hb
  have := A.hn
  have := A.cpos
  have h : (A.u:ℝ)^A.x + (A.n:ℝ)^A.h * (A.b:ℝ)^(A.z+A.h) = (A.c:ℝ)^A.z := by
    exact_mod_cast A.sum
  have he : (A.n:ℝ)^A.h * (A.b:ℝ)^(A.z+A.h) = (A.c:ℝ)^A.z * (1-A.β) := by
    unfold β
    field_simp
    linarith
  have r := congrArg log he
  rw [log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by linarith [A.beta_small] : 1-A.β ≠ 0),
      log_pow, log_pow, log_pow] at r
  push_cast at r
  exact r

lemma same_primes : A.d.primeFactors = A.n.primeFactors := by
  ext p
  have hn := A.hn.ne'
  have hd := A.hd.ne'
  simp only [Nat.mem_primeFactors,hd,hn,ne_eq,not_false_eq_true,and_true]
  refine and_congr_right fun hp => ⟨fun h => ?_,fun h => ?_⟩
  · apply hp.dvd_of_dvd_pow (n:=A.z-A.x)
    rw [A.bal]
    exact dvd_pow h A.hx.ne'
  · apply hp.dvd_of_dvd_pow (n:=A.x)
    rw [← A.bal]
    exact dvd_pow h (Nat.sub_pos_of_lt A.hxz).ne'

lemma mrel (p : ℕ) :
    A.x * A.d.factorization p = (A.z-A.x) * A.n.factorization p := by
  have hi := congrArg (fun k : ℕ => k.factorization p) A.bal.symm
  simpa only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul] using hi

lemma one_d (hx : A.x = 1) : A.d = A.n^(A.z-1) := by
  simpa only [hx,pow_one] using A.bal.symm

lemma cost_shape {p : ℕ} (hp : p ∈ A.d.primeFactors) :
    1 ≤ A.d.factorization p ∧ 1 ≤ A.n.factorization p ∧
    (A.x = 1 → 8 ≤ A.d.factorization p) ∧
    (A.z ≠ 2*A.x → A.h*A.n.factorization p = 1 → 2 ≤ A.d.factorization p) := by
  have dp := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd A.hd.ne'
    (Nat.mem_primeFactors.mp hp).2.1
  have np := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd A.hn.ne'
    (Nat.mem_primeFactors.mp (A.same_primes ▸ hp : p ∈ A.n.primeFactors)).2.1
  refine ⟨dp,np,?_,?_⟩
  · intro h
    rw [A.one_d h,Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul]
    exact le_trans (by have := A.hz; omega : 8 ≤ A.z-1) (Nat.le_mul_of_pos_right _ np)
  · intro notDouble m
    have hn : A.n.factorization p = 1 := by
      have := Nat.le_mul_of_pos_left (A.n.factorization p) A.hh
      omega
    by_contra! bad
    have h := A.mrel p
    rw [hn,show A.d.factorization p = 1 by omega,mul_one,mul_one] at h
    omega

end Reduced
end
end JesAudit
