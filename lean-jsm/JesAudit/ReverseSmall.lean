import JesAudit.Sieve
import JesAudit.Triple

namespace JesAudit
open Sieve
set_option maxHeartbeats 4000000

/-- A simultaneous bound on the two legs when both exponents exceed z. -/
theorem reverse_size {a b c x y z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (_hc : 0 < c) (zx : z < x) (xy : x < y)
    (py : a^2 + b^2 = c^2) (eq : a^x + b^y = c^z) : c^2 < 2^(z+1) := by
  let m := max a b
  have high : m^(z+1) < c^z := by
    unfold m
    rcases le_total a b with h|h
    · rw [max_eq_right h,← eq]
      exact (Nat.pow_le_pow_right hb (zx.trans xy)).trans_lt
        (Nat.lt_add_of_pos_left (pow_pos ha _))
    · rw [max_eq_left h,← eq]
      exact (Nat.pow_le_pow_right ha zx).trans_lt (Nat.lt_add_of_pos_right (pow_pos hb _))
  have bound : c^2 ≤ 2*m^2 := by
    rw [← py, two_mul]
    exact Nat.add_le_add (Nat.pow_le_pow_left (le_max_left a b) _)
      (Nat.pow_le_pow_left (le_max_right a b) _)
  have cmp := Nat.pow_le_pow_left bound (z+1)
  rw [mul_pow,pow_right_comm m 2 (z+1),pow_succ (c^2),pow_right_comm c 2 z,
      mul_comm ((c^z)^2)] at cmp
  have strict := Nat.mul_lt_mul_of_pos_left
    (Nat.pow_lt_pow_left high (by decide : (2:ℕ) ≠ 0)) (by positivity : 0 < 2^(z+1))
  exact Nat.lt_of_mul_lt_mul_right (cmp.trans_lt strict)

/-- The exponent bounds and the size test leave 224 ordered candidates. -/
def reverseTest (c : ℕ) : Bool :=
  if c < 5 then true else
  below c fun a =>
  below c fun b =>
  if a^2+b^2=c^2 ∧ a.gcd b = 1 then
    below 9 fun z =>
    if 2 ≤ z ∧ c^2 < 2^(z+1) then
      below (2*z) fun y =>
      below y fun x =>
        decide (z < x → a^x+b^y ≠ c^z)
    else true
  else true

set_option maxRecDepth 16000 in
theorem reverseChecked : below 23 reverseTest = true := by decide +kernel

theorem reverse_small {a b c x y z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hz : 2 ≤ z) (lz : z ≤ 8)
    (zx : z < x) (xy : x < y) (uy : y < 2*z)
    (co : a.Coprime b) (py : a^2+b^2=c^2) (eq : a^x+b^y=c^z) : False := by
  have bound := reverse_size ha hb hc zx xy py eq
  have lim := bound.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : z+1 ≤ 9))
  have cap : c < 23 := (Nat.pow_lt_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
    (lt_trans lim (by decide : 2^9 < 23^2))
  obtain ⟨ac,bc,_,_,_,_,c5⟩ := triple_sizes ha hb py
  have ok := atIndex reverseChecked cap
  unfold reverseTest at ok
  rw [ite_eq_right (not_lt.mpr c5)] at ok
  have test := atIndex (atIndex ok ac) bc
  rw [ite_eq_left ⟨py,co.gcd_eq_one⟩] at test
  have p := atIndex test (show z < 9 by omega)
  rw [ite_eq_left ⟨hz,bound⟩] at p
  have e := atIndex (atIndex p uy) xy
  exact (of_decide_eq_true e) zx eq

end JesAudit
