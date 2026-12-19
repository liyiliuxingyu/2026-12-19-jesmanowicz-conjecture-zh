import JesAudit.Lifting

/- Equal leg exponents. The same lifting lemma as for x=z applies
   after taking fourth powers. -/
namespace JesAudit
set_option maxHeartbeats 1200000

theorem coprime_ac {a b c : ℕ} (co : a.Coprime b) (py : a^2+b^2=c^2) :
    a.Coprime c := by
  apply Nat.coprime_of_dvd'
  intro p hp pa pc
  have v : p ∣ b^2 := (Nat.dvd_add_right (dvd_pow pa (by decide : (2:ℕ) ≠ 0))).mp
    (py.symm ▸ (dvd_pow pc (by decide : (2:ℕ) ≠ 0)))
  exact co.gcd_eq_one ▸ Nat.dvd_gcd pa (hp.dvd_of_dvd_pow v)

private theorem fourth {a b : ℕ} :
    a^4-b^4 = (a^2+b^2)*(a^2-b^2) := by
  rw [show 4=2*2 by decide,pow_mul,pow_mul,Nat.sq_sub_sq]

private theorem no_equal_aux {a b c x z : ℕ} (hb : 3 ≤ b) (lt : b < a)
    (hx : 3 ≤ x) (co : a.Coprime b) (py : a^2+b^2=c^2)
    (div : a^x+b^x ∣ c^z) : False := by
  let s := a^x+b^x
  have pa : 0 < a := by omega
  have ps : 0 < s := by unfold s; positivity
  have ac := coprime_ac co py
  have odd := (pythagorean_primes co py).2.2.1
  have facts (p : ℕ) (hp : p.Prime) (pd : p ∣ s) :
      p ≠ 2 ∧ ¬p ∣ a ∧ p ∣ a^2+b^2 := by
    have pc := hp.dvd_of_dvd_pow (pd.trans div)
    refine ⟨fun h => odd (h ▸ pc), ?_, py.symm ▸ dvd_pow pc (by decide)⟩
    intro h
    exact hp.not_dvd_one (ac.gcd_eq_one ▸ Nat.dvd_gcd h pc)
  have hd : s ∣ (a^4)^x-(b^4)^x := by
    rw [pow_right_comm a 4 x,pow_right_comm b 4 x,fourth]
    exact dvd_mul_of_dvd_right ((Nat.sq_sub_sq _ _).symm ▸
      (dvd_mul_right s (a^x-b^x) : s ∣ (a^x+b^x)*(a^x-b^x))) _
  have h1 : s ∣ (a^4-b^4)*x := by
    apply lift_divisor (Nat.pow_lt_pow_left lt (by decide)) (by omega) ps hd
    intro p hp pd
    obtain ⟨p2,nd,dv⟩ := facts p hp pd
    rw [fourth]
    exact ⟨fun e => nd (hp.dvd_of_dvd_pow e), dvd_mul_of_dvd_left dv _,fun e => (p2 e).elim⟩
  have h2 : s.Coprime (a^2-b^2) := by
    apply Nat.coprime_of_dvd'
    intro p hp pd pe
    obtain ⟨p2,nd,dv⟩ := facts p hp pd
    have h3 := Nat.pow_le_pow_left lt.le 2
    have h4 : p ∣ 2*a^2 := by
      rw [show 2*a^2 = a^2+b^2+(a^2-b^2) by omega]
      exact dvd_add dv pe
    rcases hp.dvd_mul.mp h4 with t | t
    · exact (p2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp t)).elim
    exact (nd (hp.dvd_of_dvd_pow t)).elim
  rw [fourth,mul_comm (a^2+b^2),mul_assoc] at h1
  have up := Nat.le_of_dvd (by have : 0 < x := (by omega); positivity)
    (h2.dvd_of_dvd_mul_left h1)
  have h : x ≤ b^(x-2) := by
    have h := growth3 (m:=x-3) hb
    rw [show x-3+1=x-2 by omega] at h
    omega
  have ha : x < a^(x-2) := h.trans_lt (Nat.pow_lt_pow_left lt (by omega))
  have bound := Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ha (pow_pos pa 2))
    (Nat.mul_le_mul_left (b^2) h)
  rw [← pow_add,← pow_add,Nat.add_sub_of_le (by omega : 2 ≤ x),← add_mul] at bound
  exact (not_lt_of_ge up) bound

theorem no_equal_legs {a b c n x z : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b)
    (hz : 2 ≤ z) (lt : z < x) (hn : 0 < n) (co : a.Coprime b) (py : a^2+b^2=c^2)
    (he : (n*a)^x + (n*b)^x = (n*c)^z) : False := by
  have dv : a^x+b^x ∣ c^z := by
    refine ⟨n^(x-z), ?_⟩
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hn z)
    rw [mul_comm (a^x+b^x),← mul_assoc, ← pow_add,Nat.add_sub_of_le lt.le,mul_add]
    simpa only [mul_pow] using he.symm
  rcases lt_trichotomy b a with h|h|h
  · exact no_equal_aux hb h (by omega) co py dv
  · subst b
    simp at co
    omega
  · rw [add_comm] at dv py
    exact no_equal_aux ha h (by omega) co.symm py dv

end JesAudit
