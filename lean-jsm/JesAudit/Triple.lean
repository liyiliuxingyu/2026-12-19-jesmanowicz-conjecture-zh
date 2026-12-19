import JesAudit.Normalize

namespace JesAudit
set_option maxHeartbeats 800000

theorem primitive {A B C : ℕ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (py : A^2+B^2=C^2) :
    ∃ n a b c : ℕ, 0 < n ∧ 0 < a ∧ 0 < b ∧ 0 < c ∧
      A=n*a ∧ B=n*b ∧ C=n*c ∧ a.Coprime b ∧ a^2+b^2=c^2 := by
  let n := A.gcd B
  have hn : 0 < n := Nat.gcd_pos_of_pos_left _ ha
  have da : n ∣ A := Nat.gcd_dvd_left A B
  have db : n ∣ B := Nat.gcd_dvd_right A B
  have dc : n ∣ C := by
    apply (Nat.pow_dvd_pow_iff (by decide : (2:ℕ) ≠ 0)).mp
    rw [← py]
    exact dvd_add (pow_dvd_pow_of_dvd da 2) (pow_dvd_pow_of_dvd db 2)
  have ea := (Nat.mul_div_cancel' da).symm
  have eb := (Nat.mul_div_cancel' db).symm
  have ec := (Nat.mul_div_cancel' dc).symm
  refine ⟨n,A/n,B/n,C/n,hn,Nat.div_pos (Nat.le_of_dvd ha da) hn,
    Nat.div_pos (Nat.le_of_dvd hb db) hn,Nat.div_pos (Nat.le_of_dvd hc dc) hn,
    ea,eb,ec,Nat.coprime_div_gcd_div_gcd hn,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hn 2)
  rw [mul_add,← mul_pow,← mul_pow,← mul_pow,← ea,← eb,← ec,py]

theorem triple_sizes {A B C : ℕ} (ha : 0 < A) (hb : 0 < B)
    (py : A^2+B^2=C^2) :
    A < C ∧ B < C ∧ C < A^2 ∧ C < B^2 ∧ 3 ≤ A ∧ 3 ≤ B ∧ 5 ≤ C := by
  have h1 : A < C := by nlinarith
  have h2 : B < C := by nlinarith
  have h3 : C < A^2 := by nlinarith [Nat.mul_le_mul_right (C+B) (show B+1 ≤ C from h2)]
  have h4 : C < B^2 := by nlinarith [Nat.mul_le_mul_right (C+A) (show A+1 ≤ C from h1)]
  have h5 : 3 ≤ A := by
    by_contra! h
    have hC : C ≤ 3 := by have e := Nat.pow_le_pow_left (show A ≤ 2 by omega) 2; omega
    have c3 : C = 3 := by
      by_contra hn
      have e := Nat.pow_le_pow_left (show A ≤ 1 by omega) 2
      omega
    have ea := Nat.pow_le_pow_left (show A ≤ 2 by omega) 2
    have eb := Nat.pow_le_pow_left (show B ≤ 2 by omega) 2
    subst C
    omega
  have h6 : 3 ≤ B := by
    by_contra! h
    have hC : C ≤ 3 := by have e := Nat.pow_le_pow_left (show B ≤ 2 by omega) 2; omega
    omega
  exact ⟨h1,h2,h3,h4,h5,h6,by nlinarith⟩

private theorem leg_bound {A C x z : ℕ} (ha : 0 < A) (hz : 0 < z)
    (h1 : C < A^2) (h2 : A^x < C^z) : x < 2*z := by
  by_contra! h
  have low := Nat.pow_lt_pow_left h1 hz.ne'
  rw [← pow_mul] at low
  exact (not_lt_of_ge (Nat.pow_le_pow_right ha h)) (h2.trans low)

private theorem high {A C z : ℕ} (ha : 0 < A) (lt : A < C) (hz : 2 < z) :
    A^z < A^2*C^(z-2) := by
  have h := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left lt (show z-2 ≠ 0 by omega))
    (pow_pos ha 2)
  rwa [← pow_add,Nat.add_sub_of_le hz.le] at h

theorem exponent_bounds {A B C x y z : ℕ} (ha : 0 < A) (hb : 0 < B)
    (hx : 0 < x) (xy : x ≤ y) (hz : 0 < z) (py : A^2+B^2=C^2)
    (eq : A^x+B^y=C^z) :
    (x=2 ∧ y=2 ∧ z=2) ∨ (2 ≤ z ∧ z < y ∧ y < 2*z) := by
  obtain ⟨ac,bc,_,bs,a3,b3,_⟩ := triple_sizes ha hb py
  have upper := leg_bound hb hz bs (show B^y < C^z by rw [← eq]; exact Nat.lt_add_of_pos_left (pow_pos ha _))
  have z2 : 2 ≤ z := by
    by_contra! h
    rw [show x=1 by omega,show y=1 by omega,show z=1 by omega,pow_one,pow_one,pow_one] at eq
    nlinarith
  by_cases zy : z < y
  · exact Or.inr ⟨z2,zy,upper⟩
  left
  have s := Nat.add_le_add (Nat.pow_le_pow_right ha (by omega : x ≤ z))
    (Nat.pow_le_pow_right hb (by omega : y ≤ z))
  rw [eq] at s
  by_cases z3 : 2 < z
  · have t := Nat.add_lt_add (high ha ac z3) (high hb bc z3)
    rw [← add_mul,py,← pow_add,Nat.add_sub_of_le z2] at t
    exact (not_lt_of_ge s t).elim
  have ez : z = 2 := by omega
  subst z
  by_cases x2 : x < 2
  · have h := Nat.add_lt_add_of_lt_of_le
      (Nat.pow_lt_pow_right (by omega : 1 < A) x2)
      (Nat.pow_le_pow_right hb (by omega : y ≤ 2))
    rw [eq,py] at h
    exact (lt_irrefl _ h).elim
  omega

end JesAudit
