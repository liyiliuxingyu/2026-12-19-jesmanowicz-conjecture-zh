import JesAudit.Normalize
import Mathlib.NumberTheory.Multiplicity

/- For both equalities of exponents we reduce to a single divisibility
   statement, squaring first so the 2-adic hypothesis is automatic. -/
namespace JesAudit
set_option maxHeartbeats 1200000

private theorem lifting {X Y m p : ℕ} (hp : p.Prime) (h : Y < X)
    (hx : ¬p ∣ X) (hs : p ∣ X-Y) (h4 : p=2 → 4 ∣ X-Y) (hm : 0 < m) :
    (X^m-Y^m).factorization p = (X-Y).factorization p + m.factorization p := by
  let _ : Fact (p.Prime) := ⟨hp⟩
  rw [Nat.factorization_def _ hp,Nat.factorization_def _ hp,Nat.factorization_def _ hp]
  rw [← Nat.cast_inj (R:=ℕ∞),Nat.cast_add,
    padicValNat_eq_emultiplicity (Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left h hm.ne')),
    padicValNat_eq_emultiplicity (Nat.sub_ne_zero_of_lt h),
    padicValNat_eq_emultiplicity hm.ne']
  rcases hp.eq_two_or_odd with rfl|odd
  · have hh : (4:ℤ) ∣ (X:ℤ)-Y := by
      rw [← Int.natCast_sub h.le]
      exact_mod_cast h4 rfl
    have hn : ¬(2:ℤ) ∣ X := by exact_mod_cast hx
    rw [← Int.natCast_emultiplicity,← Int.natCast_emultiplicity 2 (X-Y),
      ← Int.natCast_emultiplicity 2 m,Int.natCast_sub (Nat.pow_le_pow_left h.le m),
      Int.natCast_sub h.le]
    push_cast
    exact Int.two_pow_sub_pow' m hh hn
  exact Nat.emultiplicity_pow_sub_pow hp (Nat.odd_iff.mpr odd) hs hx m

theorem lift_divisor {X Y m d : ℕ} (h : Y < X) (hm : 0 < m) (hd : 0 < d)
    (he : d ∣ X^m-Y^m)
    (hs : ∀ p : ℕ, p.Prime → p ∣ d → ¬p ∣ X ∧ p ∣ X-Y ∧ (p=2 → 4 ∣ X-Y)) :
    d ∣ (X-Y)*m := by
  have ht : 0 < X-Y := Nat.sub_pos_of_lt h
  apply (Nat.factorization_le_iff_dvd hd.ne' (mul_pos ht hm).ne').mp
  intro p
  by_cases hp : p.Prime
  · by_cases hv : p ∣ d
    · have hh := (Nat.factorization_le_iff_dvd hd.ne'
        (Nat.sub_ne_zero_of_lt (Nat.pow_lt_pow_left h hm.ne'))).mpr he p
      obtain ⟨h1,h2,h3⟩ := hs p hp hv
      rw [Nat.factorization_mul ht.ne' hm.ne',Finsupp.add_apply]
      rw [lifting hp h h1 h2 h3 hm] at hh
      exact hh
    · rw [Nat.factorization_eq_zero_of_not_dvd hv]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime d hp]
    exact Nat.zero_le _

theorem growth3 {m b : ℕ} (hb : 3 ≤ b) : m+2 < b^(m+1) := by
  induction m with
  | zero => simpa using (show 2 < b by omega)
  | succ k ih =>
    rw [pow_succ]
    nlinarith

theorem no_x_eq_z {a b c n z y : ℕ} (hb : 3 ≤ b) (hz : 2 ≤ z) (hy : z < y)
    (hn : 0 < n) (co : a.Coprime b) (py : a^2+b^2=c^2)
    (he : (n*a)^z + (n*b)^y = (n*c)^z) : False := by
  have h0 : 0 < b := by omega
  have hx : a^2 < c^2 := by nlinarith
  have hh : c^2-a^2 = b^2 := by omega
  have eq : a^z + n^(y-z)*b^y = c^z := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hn z)
    rw [mul_add,← mul_assoc (n^z), ← pow_add, Nat.add_sub_of_le hy.le]
    simpa only [mul_pow] using he
  have e : b^y ∣ c^z-a^z := by
    rw [← eq, Nat.add_sub_cancel_left]
    exact dvd_mul_left _ _
  have e2 : b^y ∣ (c^2)^z-(a^2)^z := by
    rw [pow_right_comm c 2 z,pow_right_comm a 2 z]
    exact e.trans (Nat.sub_dvd_pow_sub_pow _ _ 2)
  have s : b^y ∣ (c^2-a^2)*z := by
    apply lift_divisor hx (by omega) (pow_pos h0 y) e2
    intro p hp pd
    have pb := hp.dvd_of_dvd_pow pd
    rw [hh]
    refine ⟨?_,dvd_pow pb (by decide),?_⟩
    · intro hd
      have hpa := hp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_pow pb (by decide : (2:ℕ) ≠ 0))).mp
        (py.symm ▸ hd))
      exact hp.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd hpa pb)
    · intro h2
      subst p
      exact pow_dvd_pow_of_dvd pb 2
  rw [hh,show y = 2+(y-2) by omega,pow_add] at s
  have hd := (Nat.mul_dvd_mul_iff_left (pow_pos h0 2)).mp s
  have hl : z < b^(z-1) := by
    have h := growth3 (m:=z-2) hb
    rw [show z-2+1=z-1 by omega] at h
    omega
  have hm := Nat.pow_le_pow_right h0 (show z-1 ≤ y-2 by omega)
  exact (not_lt_of_ge (Nat.le_of_dvd (by omega : 0 < z) hd)) (hl.trans_le hm)

end JesAudit
