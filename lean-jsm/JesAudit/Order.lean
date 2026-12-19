import JesAudit.Equal
import JesAudit.ReverseSmall
import JesAudit.ReverseLarge

namespace JesAudit
set_option maxHeartbeats 1200000

theorem no_reverse_multiple {a b c n x y z : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hn : 1 < n) (hz : 0 < z) (zx : z < x) (xy : x < y)
    (co : a.Coprime b) (py : a^2+b^2=c^2)
    (eq : (n*a)^x+(n*b)^y=(n*c)^z) : False := by
  let m := n^(x-z)
  let v := n^(y-x)
  let r := a^x+v*b^y
  have hn0 : 0 < n := by omega
  have hm : 0 < m := pow_pos hn0 _
  have hv : 0 < v := pow_pos hn0 _
  have er : c^z = m*r := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hn0 z)
    unfold r v m
    rw [← mul_assoc,← pow_add,Nat.add_sub_of_le zx.le,mul_add,← mul_assoc (n^x),
        ← pow_add,Nat.add_sub_of_le xy.le]
    simpa only [mul_pow] using eq.symm
  have hco : m.Coprime r := by
    apply Nat.coprime_of_dvd'
    intro p hp pm pr
    have pn : p ∣ n := hp.dvd_of_dvd_pow pm
    have pc := hp.dvd_of_dvd_pow (er.symm ▸ dvd_mul_of_dvd_left pm r : p ∣ c^z)
    have pv : p ∣ v := dvd_pow pn (by omega : y-x ≠ 0)
    have pa := hp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_mul_of_dvd_left pv (b^y))).mp
      (show p ∣ a^x+v*b^y from pr))
    exact (coprime_ac co py).gcd_eq_one ▸ Nat.dvd_gcd pa pc
  obtain ⟨u,d,hu,hd,ec,_,em,es⟩ := split_power hc hm hz er hco
  have d2 : 2 ≤ d := by
    have t : 1 < m := one_lt_pow₀ hn (show x-z ≠ 0 by omega)
    by_contra! h
    rw [show d=1 by omega,one_pow] at em
    omega
  have ta : a^z ≤ u^z := by
    rw [← es]
    exact (Nat.pow_le_pow_right ha zx.le).trans (Nat.le_add_right _ _)
  have tb : b^z ≤ u^z := by
    rw [← es]
    exact (Nat.pow_le_pow_right hb (zx.trans xy).le).trans
      ((Nat.le_mul_of_pos_left _ hv).trans (Nat.le_add_left _ _))
  have la : a ≤ u := le_of_not_gt (fun h => (not_lt_of_ge ta) (Nat.pow_lt_pow_left h hz.ne'))
  have lb : b ≤ u := le_of_not_gt (fun h => (not_lt_of_ge tb) (Nat.pow_lt_pow_left h hz.ne'))
  have l : u*2 ≤ c := ec.symm ▸ Nat.mul_le_mul_left u d2
  nlinarith [Nat.pow_le_pow_left la 2,Nat.pow_le_pow_left lb 2,Nat.pow_le_pow_left l 2]

theorem order_exponents {a b c n x y z : ℕ} (height : 9 ≤ z → DihedralInput)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hn : 0 < n)
    (hx : 0 < x) (xy : x ≤ y) (hz : 0 < z) (co : a.Coprime b) (py : a^2+b^2=c^2)
    (eq : (n*a)^x+(n*b)^y=(n*c)^z) :
    (x=2 ∧ y=2 ∧ z=2) ∨ (2 ≤ z ∧ x < z ∧ z < y ∧ y < 2*z) := by
  have big : (n*a)^2+(n*b)^2=(n*c)^2 := by
    rw [mul_pow,mul_pow,mul_pow,← mul_add,py]
  rcases exponent_bounds (mul_pos hn ha) (mul_pos hn hb) hx xy hz big eq with ok|⟨z2,zy,ub⟩
  · exact .inl ok
  obtain ⟨_,_,_,_,a3,b3,_⟩ := triple_sizes ha hb py
  right
  refine ⟨z2,?_,zy,ub⟩
  by_contra! zx
  rcases zx.eq_or_lt with h|h
  · subst x
    exact no_x_eq_z b3 z2 zy hn co py eq
  rcases xy.eq_or_lt with e|e
  · subst y
    exact no_equal_legs a3 b3 z2 h hn co py eq
  by_cases n1 : n=1
  · simp only [n1,one_mul] at eq
    by_cases large : 9 ≤ z
    · exact reverse_large (height large) ha hb large h zy co py eq
    exact reverse_small ha hb hc z2 (by omega) h e ub co py eq
  exact no_reverse_multiple ha hb hc (by omega) hz h e co py eq

end JesAudit
