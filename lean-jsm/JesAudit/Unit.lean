import JesAudit.Narrow
import JesAudit.Gap

namespace JesAudit.Reduced
open Real
noncomputable section
set_option maxHeartbeats 1500000
variable (A : Reduced)

private lemma unit_eq (hx : A.x=1) (hn : A.n=1) :
    A.u + A.b^(A.z+A.h) = A.c^A.z := by
  simpa only [hx,hn,pow_one,one_pow,one_mul] using A.sum

private lemma unit_lt (hx : A.x=1) (hn : A.n=1) : A.u < A.c := by
  simpa only [A.one_d hx,hn,one_pow,mul_one] using A.lt

private lemma mod32 {a b c : ℕ} (odd : ¬2 ∣ c) (py : a^2+b^2=c^2)
    (e : 32 ∣ c^9-a) (le : a ≤ c^9) : 8 ∣ b := by
  have table : ∀ i : Fin 32, i.val % 2 ≠ 0 → (i.val^9)^2 % 32 = i.val^2 % 32 := by
    decide +kernel
  have squares : ∀ i : Fin 32, i.val^2 % 32 = 0 → i.val % 8 = 0 := by
    decide +kernel
  have t : ((c%32)^9)^2 % 32 = (c%32)^2 % 32 :=
    table ⟨c%32,by omega⟩ (by change c%32%2 ≠ 0; omega)
  have e1 : c^9%32 = a%32 := by omega
  have eq : a^2%32 = c^2%32 := by
    rw [Nat.pow_mod a,← e1,← Nat.pow_mod, Nat.pow_mod c 2]
    rw [Nat.pow_mod (c^9),Nat.pow_mod c 9,← Nat.pow_mod ((c%32)^9)]
    exact t
  have e2 := congrArg (fun x : ℕ => x%32) py
  have h2 : b^2%32 = 0 := by omega
  rw [Nat.pow_mod] at h2
  have bb : b%32%8=0 := squares ⟨b%32,by omega⟩ h2
  omega

theorem even_b (hx : A.x=1) (hn : A.n=1) (spec : A.Exchanged) : 2 ∣ A.b := by
  have hd : A.d = 1 := by simp [A.one_d hx,hn]
  by_contra no
  have he : 2 ∣ A.u := by
    have e := A.has2
    rw [hd,mul_one] at e
    exact (Nat.prime_two.dvd_mul.mp e).resolve_right no
  have shift : adj A.u 0.51 = adj A.u 0.293 + 0.217*log 2 := by
    simp only [adj,oneAt,he,↓reduceIte]
    linarith
  have hi := A.costU 0.51 (by simp only [I,hx,↓reduceIte]; norm_num [r₀])
  rw [shift] at hi
  simp only [I,hx,↓reduceIte] at hi
  obtain ⟨X,Z,H,h⟩ := spec
  have hc := A.corrections 0.293
  have h1 : adj A.d 0.293 = 0 := by norm_num [hd,adj,oneAt]
  rw [h1] at hc
  have hb := A.log_balance
  rw [hn,Nat.cast_one,log_one,mul_zero,zero_add] at hb
  have hr := congrArg (fun a => s₁*a) hb
  have out : (s₁+t-1/6)*(A.z*log A.c) < 0.147 + (r₀*log A.u-0.217*log 2) := by
    apply last_bound H (A.beta_tiny hx)
    linarith only [hi,A.costB',A.costC',hc,hr,h]
  unfold s₁ t r₀ at out
  have pos : 0 ≤ log A.c := by linarith [A.leC,log_five_gt_d9]
  linarith [A.leUD,A.d0,log_two_gt_d9,mul_le_mul_of_nonneg_right A.z9 pos]

theorem eight_b (hx : A.x=1) (hn : A.n=1) (hz : A.z=9)
    (py : (A.u*A.d)^2+A.b^2=A.c^2) (spec : A.Exchanged) : 8 ∣ A.b := by
  have even := A.even_b hx hn spec
  have e := A.unit_eq hx hn
  rw [hz] at e
  simp only [A.one_d hx,hn,one_pow,mul_one] at py
  apply mod32 A.eC py _ (by omega)
  rw [← e, Nat.add_sub_cancel_left]
  exact (show 32 ∣ 2^5 by decide).trans
    ((pow_dvd_pow_of_dvd even 5).trans (pow_dvd_pow _ (by omega)))

lemma cost_thirty (he : 8 ∣ A.b) :
    s₁*((A.z:ℝ)+A.h) * log A.b + adj A.b 0.393 ≤ A.B' := by
  rw [← linear_total A.hb]
  apply total_adj A.hb
  intro p hp
  rw [mul_assoc]
  have h : (10:ℝ) ≤ (A.z:ℝ)+A.h := by
    exact_mod_cast (show 10 ≤ A.z + A.h by have := A.hz; have := A.hh; omega)
  have hh (h2 : p=2) : (30:ℝ) ≤ ((A.z:ℝ)+A.h)*val A.b p := by
    subst p
    have hs := (Nat.factorization_le_iff_dvd
      (by norm_num : 2^3 ≠ 0) A.hb.ne').mpr (show 2^3 ∣ A.b from he) 2
    rw [Nat.prime_two.factorization_pow] at hs
    norm_num at hs
    have v : 3 ≤ val A.b 2 := by unfold val; exact_mod_cast hs
    nlinarith
  apply le_trans _ (qThirty_ok p (h.trans (le_mul_of_one_le_right (by linarith) (val_one hp))) hh)
  exact sub_le_self _ (by unfold ell; split <;> norm_num)

theorem cap9 (hx : A.x=1) (hn : A.n=1) (he : 8 ∣ A.b) (spec : A.Exchanged) :
    A.c < 4096 := by
  obtain ⟨X,Z,H,h⟩ := spec
  have hd : A.d = 1 := by simp [A.one_d hx,hn]
  have hi := A.costU 0.393 (by simp only [I,hx,↓reduceIte]; norm_num [r₀])
  simp only [I,hx,↓reduceIte] at hi
  have hc := A.corrections 0.393
  have h1 : adj A.d 0.393 = 0 := by norm_num [hd,adj,oneAt]
  rw [h1] at hc
  have hb := A.log_balance
  rw [hn,Nat.cast_one,log_one,mul_zero,zero_add] at hb
  have hr := congrArg (fun a => s₁*a) hb
  have out : (s₁+t-1/6)*(A.z*log A.c) < 0.147 + (r₀*log A.u-0.1*log 2) := by
    apply last_bound H (A.beta_tiny hx)
    linarith only [hi,A.cost_thirty he,A.costC',hc,hr,h]
  unfold s₁ t r₀ at out
  have pos : 0 ≤ log A.c := by linarith [A.leC,log_five_gt_d9]
  apply A.cast_limit 12
  push_cast
  linarith [A.leUD,A.d0,log_two_gt_d9,mul_le_mul_of_nonneg_right A.z9 pos]

theorem cap10 (hx : A.x=1) (hn : A.n=1) (hz : 10 ≤ A.z) (spec : A.Exchanged) :
    A.c < 64 := by
  have h := A.exchanged_height hx hn spec
  have h10 : (10:ℝ) ≤ A.z := by exact_mod_cast hz
  unfold s₁ t r₀ at h
  have pos : 0 ≤ log A.c := by linarith [A.leC,log_five_gt_d9]
  apply A.cast_limit 6
  push_cast
  linarith [A.leUD,A.d0,log_two_gt_d9,mul_le_mul_of_nonneg_right h10 pos]

open Sieve in
theorem no_unit (py : (A.u*A.d)^2+A.b^2=A.c^2) (hh : A.h < A.z)
    (hx : A.x=1) (hn : A.n=1) (spec : A.Exchanged) : False := by
  have e := A.unit_eq hx hn
  have ac := A.unit_lt hx hn
  have bc := (triple_sizes (mul_pos A.hu A.hd) A.hb py).2.1
  have lo := A.hh
  have hz := A.hz
  by_cases h : A.z=9
  · have dv := A.eight_b hx hn h py spec
    have cap := A.cap9 hx hn dv spec
    obtain ⟨i,hi⟩ := dv
    apply gap_sound (by omega) A.hu ac cap e
    rw [h,hi,show 9+A.h = 10+(A.h-1) by omega]
    have yes := atIndex (atIndex nine (by omega : i < 512)) (by omega : A.h-1 < 8)
    exact yes
  have cap := A.cap10 hx hn (by omega) spec
  have z11 := (A.last_range hx hn spec).1
  apply gap_sound (by omega) A.hu ac cap e
  by_cases t : A.z=10
  · rw [t,show 10+A.h=11+(A.h-1) by omega]
    have yes := atIndex (atIndex ten (bc.trans cap)) (by omega : A.h-1 < 9)
    exact yes
  rw [show A.z=11 by omega,show 11+A.h=12+(A.h-1) by omega]
  have yes := atIndex (atIndex eleven (bc.trans cap)) (by omega : A.h-1 < 10)
  exact yes

end
end JesAudit.Reduced
