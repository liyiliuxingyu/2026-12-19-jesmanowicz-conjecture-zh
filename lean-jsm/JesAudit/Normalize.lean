import JesAudit.Height

namespace JesAudit
set_option maxHeartbeats 1400000

private theorem modEight :
    ∀ i j k : Fin 8, (i.val^2 + j.val^2)%8 = k.val^2%8 →
    ¬(i.val%2=0 ∧ j.val%2=0) →
      (i.val%2=0 → i.val%4=0) ∧ (j.val%2=0 → j.val%4=0) ∧
      k.val%2 ≠ 0 ∧ (i.val%2=0 ∨ j.val%2=0) := by decide

private theorem modThree :
    ∀ i j k : Fin 3, (i.val^2 + j.val^2)%3 = k.val^2%3 →
    ¬(i.val=0 ∧ j.val=0) → k.val ≠ 0 ∧ (i.val=0 ∨ j.val=0) := by decide

private theorem residue {a b c : ℕ} (p : ℕ) (e : a^2+b^2=c^2) :
    ((a%p)^2+(b%p)^2)%p = (c%p)^2%p := by
  have he := congrArg (fun i => i%p) e
  rw [Nat.add_mod, Nat.pow_mod, Nat.pow_mod b, Nat.pow_mod c, ← Nat.add_mod] at he
  exact he

theorem pythagorean_primes {a b c : ℕ} (co : a.Coprime b) (he : a^2+b^2=c^2) :
    (2 ∣ a → 4 ∣ a) ∧ (2 ∣ b → 4 ∣ b) ∧ ¬ 2 ∣ c ∧ ¬ 3 ∣ c ∧
    2 ∣ a*b ∧ 3 ∣ a*b := by
  have notBoth (p : ℕ) (hp : p.Prime) : ¬(p ∣ a ∧ p ∣ b) :=
    fun e => hp.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd e.1 e.2)
  have l₂ := notBoth 2 Nat.prime_two
  have l₃ := notBoth 3 Nat.prime_three
  rw [Nat.prime_two.dvd_mul,Nat.prime_three.dvd_mul]
  simp only [Nat.dvd_iff_mod_eq_zero] at l₂ l₃ ⊢
  have e := modEight ⟨a%8,by omega⟩ ⟨b%8,by omega⟩ ⟨c%8,by omega⟩ (residue 8 he)
  have f := modThree ⟨a%3,by omega⟩ ⟨b%3,by omega⟩ ⟨c%3,by omega⟩ (residue 3 he)
  simp only [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8),
    Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 8)] at e
  exact ⟨(e l₂).1,(e l₂).2.1,(e l₂).2.2.1,(f l₃).1,(e l₂).2.2.2,(f l₃).2⟩

theorem split_power {a m r x : ℕ} (ha : 0 < a) (hm : 0 < m)
    (hx : 0 < x) (eq : a^x = m*r) (co : m.Coprime r) :
    ∃ u d : ℕ, 0 < u ∧ 0 < d ∧ a = u*d ∧ u.Coprime d ∧ m = d^x ∧ r = u^x := by
  have hr : 0 < r := by
    have ht : 0 < m*r := eq ▸ (pow_pos ha x)
    exact Nat.pos_of_mul_pos_left ht
  let d := a.gcd m
  have dvd : d ∣ a := Nat.gcd_dvd_left a m
  have hd : 0 < d := Nat.pos_of_dvd_of_pos dvd ha
  have bal : m = d^x := by
    refine Nat.eq_of_factorization_eq hm.ne' (by positivity) fun p => ?_
    have g := congrArg (fun n : ℕ => n.factorization p) eq
    simp only [Nat.factorization_pow, Nat.factorization_mul hm.ne' hr.ne',
      Finsupp.smul_apply,smul_eq_mul,Finsupp.add_apply] at g
    unfold d
    rw [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
      Nat.factorization_gcd ha.ne' hm.ne']
    change m.factorization p = x * min (a.factorization p) (m.factorization p)
    by_cases h : m.factorization p = 0
    · simp [h]
    have hr0 : r.factorization p = 0 := by
      have hp : p.Prime := by
        by_contra hnp
        exact h (Nat.factorization_eq_zero_of_not_prime m hnp)
      have hv : p ∣ m := by
        by_contra hn
        exact h (Nat.factorization_eq_zero_of_not_dvd hn)
      exact Nat.factorization_eq_zero_of_not_dvd fun hv' =>
        hp.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd hv hv')
    rw [hr0,add_zero] at g
    rw [min_eq_left ((Nat.le_mul_of_pos_left _ hx).trans g.le)]
    exact g.symm
  obtain ⟨u,eu⟩ := dvd
  have hu : 0 < u := Nat.pos_of_mul_pos_left (eu ▸ ha : 0 < d*u)
  have er : r = u^x := by
    apply Nat.eq_of_mul_eq_mul_left hm
    rw [← eq,eu,mul_pow,← bal]
  have ud : u.Coprime d := by
    apply Nat.coprime_of_dvd'
    intro p _ hp hq
    apply (co.gcd_eq_one ▸ Nat.dvd_gcd (show p ∣ m by rw [bal]; exact dvd_pow hq hx.ne')
      (show p ∣ r by rw [er]; exact dvd_pow hp hx.ne'))
  exact ⟨u,d,hu,hd,by rw [eu,mul_comm],ud,bal,er⟩

/-- Factor out an arbitrary common multiple in the crossed case.
    No bound on n is assumed. -/
theorem normalize {a b c n x h z : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 5 ≤ c) (hn : 0 < n) (hx : 0 < x) (hh : 0 < h)
    (hxz : x < z) (hz : 9 ≤ z) (co : a.Coprime b)
    (pyth : a^2+b^2=c^2)
    (eq : (n*a)^x + (n*b)^(z+h) = (n*c)^z) :
    ∃ A : Reduced, A.u*A.d = a ∧ A.b = b ∧ A.c = c ∧ A.n = n ∧
        A.x = x ∧ A.z = z ∧ A.h = h := by
  have ac : a.Coprime c := by
    apply Nat.coprime_of_dvd'
    intro p hp pa pc
    have v : p ∣ b^2 := (Nat.dvd_add_right (dvd_pow pa (by decide : (2:ℕ) ≠ 0))).mp
      (pyth.symm ▸ (dvd_pow pc (by decide : (2:ℕ) ≠ 0)))
    exact co.gcd_eq_one ▸ Nat.dvd_gcd pa (hp.dvd_of_dvd_pow v)
  have hlt : a < c := by nlinarith [mul_pos hb hb]
  let m := n^(z-x)
  let v := n^h*b^(z+h)
  have hmp : 0 < m := pow_pos hn _
  have hnz : n^x*m = n^z := by unfold m; rw [← pow_add,Nat.add_sub_of_le hxz.le]
  have eq' : a^x + m*v = m*c^z := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hn x)
    rw [mul_add,← mul_assoc (n^x) m v,← mul_assoc (n^x) m (c^z),hnz]
    simp only [mul_pow,pow_add n, mul_assoc] at eq
    simpa only [v,mul_assoc] using eq
  have dvd : m ∣ a^x := (Nat.dvd_add_left (dvd_mul_right m v)).mp
    (eq'.symm ▸ dvd_mul_right m (c^z))
  obtain ⟨r,he⟩ := dvd
  have hv : r+v = c^z := by
    apply Nat.eq_of_mul_eq_mul_left hmp
    rw [mul_add,← he,eq']
  have hco : m.Coprime r := by
    apply Nat.coprime_of_dvd'
    intro p hp pm pr
    have pa := hp.dvd_of_dvd_pow (he.symm ▸ dvd_mul_of_dvd_left pm r : p ∣ a^x)
    have pn : p ∣ n := hp.dvd_of_dvd_pow pm
    have pv : p ∣ v := dvd_mul_of_dvd_left (dvd_pow pn hh.ne') _
    have pc := hp.dvd_of_dvd_pow (hv ▸ dvd_add pr pv : p ∣ c^z)
    exact ac.gcd_eq_one ▸ Nat.dvd_gcd pa pc
  obtain ⟨u,d,hu,hd,ea,hud,bal,er⟩ := split_power ha hmp hx he hco
  subst a
  obtain ⟨e,eB,eC,c3,has2,has3⟩ := pythagorean_primes co pyth
  have eU (h2 : 2 ∣ u) : 4 ∣ u := by
    have h4 : Nat.Coprime 4 d := (hud.of_dvd_left h2).pow_left 2
    exact h4.dvd_of_dvd_mul_right (e (dvd_mul_of_dvd_left h2 _))
  have eD (h2 : 2 ∣ d) : 4 ∣ d := by
    have h4 : Nat.Coprime 4 u := (hud.symm.of_dvd_left h2).pow_left 2
    exact h4.dvd_of_dvd_mul_left (e (dvd_mul_of_dvd_right h2 _))
  rw [er] at hv
  exact ⟨⟨u,d,n,b,c,x,z,h,hu,hd,hn,hb,hc,hx,hz,hh,hxz,hlt,hud,co,
    eU,eD,eB,eC,c3,has2,has3,bal,hv⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end JesAudit
