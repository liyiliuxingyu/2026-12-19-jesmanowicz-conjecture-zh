import JesAudit.Data

namespace JesAudit
open Sieve
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

def cutoff (y z : ℕ) : ℕ := if z = 8 ∧ y = 9 then 2^32 else 2^24

def matchRow (x y z : ℕ) (R : Record) : Bool :=
  decide (R.x = x ∧ R.y = y ∧ R.z = z)

def Record.Y (R : Record) := R.y / (R.y.gcd R.z)
def Record.D (R : Record) := (R.y-R.z) / (R.y.gcd R.z)

def goodRow (R : Record) : Bool :=
  decide (0 < R.s ∧ R.s ≤ R.L ∧ 0 < R.q ∧ R.q < 2^22 ∧ 0 < R.denom ∧
    0 < R.Y ∧ 0 < R.D ∧ R.D*R.y = R.Y*(R.y-R.z) ∧
    (2^22)^R.Y ≤ R.q^R.Y * cutoff R.y R.z ∧
    R.error * R.denom < R.leading.natAbs * 2^128 ∧
    R.leading.natAbs * 2^128 + R.error * R.denom < R.denom * 2^128)

theorem margins : records.all goodRow = true := by decide +kernel

theorem allRows : (below 7 fun j =>
    below (1+j) fun k =>
    below (1+j) fun i => records.any (matchRow (1+i) (3+j+k) (2+j))) = true := by
  decide +kernel

theorem has_record {x y z : ℕ} (hx : 0 < x) (hz : 2 ≤ z) (uz : z ≤ 8)
    (xz : x < z) (zy : z < y) (uy : y < 2*z) :
    ∃ R ∈ records, R.x = x ∧ R.y = y ∧ R.z = z := by
  have e1 := atIndex allRows (show z-2 < 7 by omega)
  have e2 := atIndex e1 (show y-z-1 < 1+(z-2) by omega)
  have e3 := atIndex e2 (show x-1 < 1+(z-2) by omega)
  rw [show 1+(x-1) = x by omega,show 3+(z-2)+(y-z-1) = y by omega,
      show 2+(z-2) = z by omega] at e3
  obtain ⟨r,hr,e⟩ := List.any_eq_true.mp e3
  exact ⟨r,hr,of_decide_eq_true e⟩

def hitTest (p : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let (a,b,c,y,z) := p
  below (z-1) fun i => decide (a^(1+i)+b^y ≠ c^z)

theorem hitTests : hits.all hitTest = true := by decide +kernel

/-- Only completeness of the square-hit list. No x or exceptional-solution
    predicate occurs in this finite input. -/
def RootCoverage : Prop :=
  ∀ A B C y z : ℕ, 0 < A → 0 < B → 0 < C → 2 ≤ z → z ≤ 8 → z < y → y < 2*z →
    C < cutoff y z → A^2+B^2=C^2 → (C-1)^z < B^y → B^y < C^z →
    (A,B,C,y,z) ∈ hits

theorem small_bounded (coverage : RootCoverage) {A B C x y z : ℕ}
    (ha : 0 < A) (hb : 0 < B) (ac : A < C)
    (hx : 0 < x) (hz : 2 ≤ z) (uz : z ≤ 8) (xz : x < z) (zy : z < y) (uy : y < 2*z)
    (py : A^2+B^2=C^2) (eq : A^x+B^y=C^z) (hc : C < cutoff y z) : False := by
  have c2 : 2 ≤ C := by omega
  have h1 := (Nat.pow_lt_pow_left ac hx.ne').trans_le
    (Nat.pow_le_pow_right (by omega : 0 < C) (by omega : x ≤ z-1))
  have h2 : (C-1)^z < (C-1)*C^(z-1) := by
    have e := Nat.mul_lt_mul_of_pos_left
      (Nat.pow_lt_pow_left (by omega : C-1 < C) (by omega : z-1 ≠ 0)) (by omega : 0 < C-1)
    rw [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ z)] at e
    exact e
  have h3 : (C-1)*C^(z-1)+C^(z-1) = C^z := by
    rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega : 1 ≤ C),
        ← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ z)]
  have hp := pow_pos ha x
  have mem := coverage A B C y z ha hb (by omega) hz uz zy uy hc py (by omega) (by omega)
  have test : below (z-1) (fun i => decide (A^(1+i)+B^y ≠ C^z)) = true :=
    List.all_eq_true.mp hitTests _ mem
  have e := atIndex test (show x-1 < z-1 by omega)
  rw [show 1+(x-1)=x by omega] at e
  exact (of_decide_eq_true e) eq

end JesAudit
