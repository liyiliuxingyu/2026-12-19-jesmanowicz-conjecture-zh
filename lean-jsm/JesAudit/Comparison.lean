import JesAudit.Height

/- One analytic comparison for primitive sums. There is no Pythagorean
   equation or comparison of x and z in this statement. -/
namespace JesAudit
open Real
noncomputable section
set_option maxHeartbeats 1400000

def regularGain (u n b c x z h : ℕ) : ℝ :=
  total u (fun p => small p (x * val u p)) +
  total n (fun p => onD p (h * val n p)) +
  total b (fun p => onB p (((z:ℝ)+h)*val b p)) +
  total c (fun p => qNine (z * val c p))

def swappedGain (u b c x z h : ℕ) : ℝ :=
  total u (fun p => small p (x * val u p)) +
  total b (fun p => qTen p (((z:ℝ)+h)*val b p)) +
  total c (fun p => onC (z * val c p))

/-- One choice of the two orientations for each primitive sum.
    The local profiles are definite integrals. This input includes their
    admissibility and the global comparison, not a bound on solutions. -/
def DihedralInput : Prop :=
  ∀ u n b c x z h : ℕ,
    0 < u → 0 < n → 0 < b → 5 ≤ c → 0 < x → 9 ≤ z → 0 < h →
    u.Coprime n → u.Coprime b → n.Coprime b →
    (2 ∣ u → 4 ∣ u) → (2 ∣ b → 4 ∣ b) → ¬2 ∣ c → ¬3 ∣ c →
    2 ∣ u*n*b → 3 ∣ u*n*b →
    u^x + n^h*b^(z+h) = c^z → 2*u^x ≤ c^z →
    ∃ X Z : ℝ, Arch ((u:ℝ)^x / (c:ℝ)^z) X Z ∧
      (if x=1 ∧ n=1 then swappedGain u b c x z h
       else regularGain u n b c x z h) < rhs (z * log c) Z

namespace Reduced
variable (A : Reduced)

lemma support {p : ℕ} (hp : p.Prime) : p ∣ A.d ↔ p ∣ A.n := by
  have he := A.same_primes
  have t := Finset.ext_iff.mp he p
  simpa only [Nat.mem_primeFactors, hp, A.hd.ne', A.hn.ne',ne_eq,not_false_eq_true,
    true_and,and_true] using t

lemma half : 2*A.u^A.x ≤ A.c^A.z := by
  have c0 := A.cpos
  have c2 := A.hc
  have uc := (Nat.le_mul_of_pos_right _ A.hd).trans A.lt.le
  calc
    _ ≤ A.c * A.c^A.x := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left uc _)
    _ = A.c^(A.x+1) := (pow_succ' _ _).symm
    _ ≤ _ := Nat.pow_le_pow_right c0 A.hxz

lemma comparison (input : DihedralInput) :
    if A.x=1 ∧ A.n=1 then A.Exchanged else A.Ordinary := by
  have un : A.u.Coprime A.n := by
    apply Nat.coprime_of_dvd'
    intro p hp pu pn
    exact A.cop.gcd_eq_one ▸ Nat.dvd_gcd pu ((A.support hp).mpr pn)
  have ub : A.u.Coprime A.b := A.copB.of_dvd_left (dvd_mul_right _ _)
  have nb : A.n.Coprime A.b := by
    apply Nat.coprime_of_dvd'
    intro p hp pn pb
    have pud : p ∣ A.u*A.d := dvd_mul_of_dvd_right ((A.support hp).mpr pn) _
    exact A.copB.gcd_eq_one ▸ Nat.dvd_gcd pud pb
  have changeSupport {p : ℕ} (hp : p.Prime) (hd : p ∣ A.u*A.d*A.b) :
      p ∣ A.u*A.n*A.b := by
    simpa only [hp.dvd_mul,A.support hp] using hd
  obtain ⟨X,Z,H,ineq⟩ := input A.u A.n A.b A.c A.x A.z A.h
    A.hu A.hn A.hb A.hc A.hx A.hz A.hh un ub nb A.eU A.eB A.eC A.c3
    (changeSupport Nat.prime_two A.has2) (changeSupport Nat.prime_three A.has3)
    A.sum A.half
  by_cases e : A.x=1 ∧ A.n=1
  · rw [ite_eq_left e] at ineq ⊢
    exact ⟨X,Z,H,ineq⟩
  · rw [ite_eq_right e] at ineq ⊢
    refine ⟨X,Z,H,?_⟩
    unfold D
    rw [total_congr A.same_primes]
    exact ineq

end Reduced
end
end JesAudit
