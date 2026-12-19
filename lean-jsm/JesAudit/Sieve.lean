import JesAudit.Gain

namespace JesAudit
namespace Sieve

/-- A short Boolean loop with a kernel proof of its universal property. -/
def below : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | k+1, f => f k && below k f

theorem atIndex {k i : ℕ} {f : ℕ → Bool} (yes : below k f = true) (hi : i < k) :
    f i = true := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [below,Bool.and_eq_true] at yes
    by_cases h : i = k
    · exact h.symm ▸ yes.1
    exact ih yes.2 (by omega)

def test (c : ℕ) : Bool :=
  if c < 5 ∨ c%2 = 0 ∨ c%3 = 0 then true else
    below c fun a =>
    below c fun b =>
    if a^2+b^2 = c^2 ∧ a.gcd b = 1 then
      below (a+1) fun u =>
      if 0 < u ∧ a%u = 0 then
        below 6 fun k =>
        below (7+k) fun i =>
          decide ((c^(9+k)-u^(2+i)) % b^(10+k) ≠ 0)
      else true
    else true

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem checked : below 64 test = true := by decide +kernel

theorem obstruct {a b c u x z : ℕ} (hc : 5 ≤ c) (cap : c < 64)
    (odd : ¬2 ∣ c) (three : ¬3 ∣ c)
    (ac : a < c) (bc : b < c) (co : a.Coprime b) (py : a^2+b^2=c^2)
    (hu : 0 < u) (ua : u ∣ a) (ha : 0 < a)
    (hz : 9 ≤ z) (uz : z ≤ 14) (hx : 2 ≤ x) (xz : x < z) :
    ¬ b^(z+1) ∣ c^z-u^x := by
  have hc2 := mt (Nat.dvd_iff_mod_eq_zero).mpr odd
  have hc3 := mt (Nat.dvd_iff_mod_eq_zero).mpr three
  have t := atIndex checked cap
  unfold test at t
  rw [ite_eq_right (by omega)] at t
  have ab := atIndex (atIndex t ac) bc
  rw [ite_eq_left ⟨py,co.gcd_eq_one⟩] at ab
  have uu := atIndex ab (show u < a+1 from Nat.lt_succ_of_le (Nat.le_of_dvd ha ua))
  rw [ite_eq_left ⟨hu,Nat.dvd_iff_mod_eq_zero.mp ua⟩] at uu
  have r := atIndex (atIndex uu (by omega : z-9 < 6)) (by omega : x-2 < 7+(z-9))
  rw [show 9+(z-9)=z by omega,show 2+(x-2)=x by omega,show 10+(z-9)=z+1 by omega] at r
  exact fun h => (of_decide_eq_true r) (Nat.dvd_iff_mod_eq_zero.mp h)

end Sieve
end JesAudit
