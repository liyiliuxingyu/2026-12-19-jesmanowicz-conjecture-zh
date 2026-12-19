import JesAudit.Reduced

namespace JesAudit.Reduced
open Real Finset
noncomputable section
set_option maxHeartbeats 1200000
variable (A : Reduced)

def U := total A.u (fun p => small p (A.x * val A.u p))
def D := total A.d (fun p => onD p (A.h * val A.n p))
def B := total A.b (fun p => onB p (((A.z:ℝ)+A.h)*val A.b p))
def C := total A.c (fun p => qNine (A.z * val A.c p))
def B' := total A.b (fun p => qTen p (((A.z:ℝ)+A.h)*val A.b p))
def C' := total A.c (fun p => onC (A.z * val A.c p))

lemma I_val : 0.13 ≤ A.I := by
  unfold I r₀
  split <;> norm_num

lemma costU (q : ℝ) (hq : q ≤ 2*A.I) :
    -(A.I * log A.u) + adj A.u q ≤ A.U := by
  rw [← neg_mul,← linear_total A.hu]
  apply total_adj A.hu
  intro p hp
  have h := val_one hp
  have hx : (1:ℝ) ≤ A.x := by exact_mod_cast A.hx
  have hmul := le_mul_of_one_le_left (by linarith : 0 ≤ val A.u p) hx
  have e (he : p=2) : 2 ≤ val A.u p := by
    subst p
    exact val_two A.hu (A.eU (Nat.mem_primeFactors.mp hp).2.1)
  have hoff := small_ok p (h.trans hmul) (fun h => (e h).trans hmul)
  have hi := A.I_val
  by_cases h2 : p=2
  · have hv := e h2
    have hm := hv.trans hmul
    subst p
    rw [ite_eq_left rfl,ite_eq_right (by decide : (2:ℕ) ≠ 3)]
    linarith [smallTwo hm, mul_le_mul_of_nonneg_left hv (show 0 ≤ A.I by linarith)]
  apply le_trans _ hoff
  rw [ite_eq_right h2]
  have big := le_mul_of_one_le_right (by linarith : 0 ≤ A.I) h
  by_cases lt : (A.x:ℝ) * val A.u p < 2
  ·   rw [ite_eq_left lt]
      have hx1 : A.x = 1 := by
        have h1 := le_mul_of_one_le_right (by linarith : 0 ≤ (A.x:ℝ)) h
        have ht : (A.x:ℝ) < 2 := by linarith
        have : A.x < 2 := by exact_mod_cast ht
        have := A.hx
        omega
      have eI : A.I = r₀ := by simp [I,hx1]
      linarith
  · rw [ite_eq_right lt]
    linarith

lemma costD_aux (q : ℝ) (hq : q ≤ 0.20 ∨ (A.K = 0.247 ∧ q ≤ 0.44)) :
    t*A.h*log A.n - A.K*log A.d + adj A.d q ≤ A.D := by
  have q1 : A.x = 1 → q ≤ 0.20 := by
    intro hx
    norm_num [K,hx] at hq ⊢
    exact hq
  have q2 : A.z ≠ 2*A.x → q ≤ 0.20 := by
    intro h
    rcases hq with hq|⟨hK,_⟩
    · exact hq
    unfold K at hK
    split_ifs at hK <;> norm_num at hK
  rw [← linear_total A.hn, ← total_congr A.same_primes, ← linear_total A.hd]
  have he (f g : ℕ → ℝ) : total A.d f - total A.d g = total A.d (fun p => f p-g p) := by
    simp only [total,sub_mul,Finset.sum_sub_distrib]
  rw [he]
  apply total_adj A.hd
  intro p hp
  obtain ⟨_,h₁,h₈,hs⟩ := A.cost_shape hp
  have hm : 1 ≤ A.h*A.n.factorization p := Nat.mul_pos A.hh h₁
  have h := onD_ok p hm
  rw [Nat.cast_mul] at h
  change t*((A.h:ℝ)*val A.n p) - onD p ((A.h:ℝ)*val A.n p) ≤ _ at h
  have hv := val_one hp
  have h8 (he : A.x = 1) : 8 ≤ val A.d p := by unfold val; exact_mod_cast h₈ he
  have h2 (he : p=2) : 2 ≤ val A.d p := by
    subst p
    exact val_two A.hd (A.eD (Nat.mem_primeFactors.mp hp).2.1)
  have h9 (he : A.z ≠ 2*A.x) (hm1 : A.h*A.n.factorization p = 1) : 2 ≤ val A.d p := by
    unfold val
    exact_mod_cast hs he hm1
  have cover :
      (if p = 2 then (0.054:ℝ) else if A.h*A.n.factorization p = 1 then 0.247 else 0.13)
      + (if p = 2 then q else 0) ≤ A.K*val A.d p := by
    unfold K
    by_cases hx : A.x=1
    · rw [ite_eq_left hx]
      split_ifs <;> linarith [h8 hx,q1 hx]
    rw [ite_eq_right hx]
    by_cases he : p=2
    · rw [ite_eq_left he,ite_eq_left he]
      have qu : q ≤ 0.44 := by rcases hq with hq | hq <;> linarith
      split <;> first | linarith [h2 he] | linarith [h2 he,q2 (by assumption)]
    rw [ite_eq_right he,ite_eq_right he]
    by_cases hz : A.z=2*A.x
    · rw [ite_eq_left hz]
      split <;> linarith
    rw [ite_eq_right hz]
    split
    · next h1 => linarith [h9 hz h1]
    · linarith
  linarith

lemma costD : t*A.h*log A.n - A.K*log A.d + adj A.d 0.20 ≤ A.D :=
  A.costD_aux _ (.inl le_rfl)

lemma costB :
    t*((A.z:ℝ)+A.h) * log A.b + adj A.b 0.20 ≤ A.B := by
  rw [← linear_total A.hb]
  apply total_adj A.hb
  intro p hp
  rw [mul_assoc]
  have h : (10:ℝ) ≤ (A.z:ℝ)+A.h := by
    exact_mod_cast (show 10 ≤ A.z + A.h by have := A.hz; have := A.hh; omega)
  exact onB_ok p (h.trans (le_mul_of_one_le_right (by linarith) (val_one hp)))

lemma costC : s₀ * A.z * log A.c ≤ A.C := by
  rw [← linear_total A.cpos]
  apply total_monotone
  intro p hp
  rw [mul_assoc]
  have h : (9:ℝ) ≤ A.z := by exact_mod_cast A.hz
  exact qNine_ok (h.trans (le_mul_of_one_le_right (by linarith) (val_one hp)))

lemma costB' :
    s₁*((A.z:ℝ)+A.h) * log A.b + adj A.b 0.293 ≤ A.B' := by
  rw [← linear_total A.hb]
  apply total_adj A.hb
  intro p hp
  rw [mul_assoc]
  have h : (10:ℝ) ≤ (A.z:ℝ)+A.h := by
    exact_mod_cast (show 10 ≤ A.z + A.h by have := A.hz; have := A.hh; omega)
  have he (h2 : p=2) : (20:ℝ) ≤ ((A.z:ℝ)+A.h)*val A.b p := by
    subst p
    have v := val_two A.hb (A.eB (Nat.mem_primeFactors.mp hp).2.1)
    nlinarith
  apply le_trans _ (qTen_ok p (h.trans (le_mul_of_one_le_right (by linarith) (val_one hp))) he)
  exact sub_le_self _ (by unfold ell; split <;> norm_num)

lemma costC' : t * A.z * log A.c ≤ A.C' := by
  rw [← linear_total A.cpos]
  apply total_monotone
  intro p hp
  rw [mul_assoc]
  have h : (9:ℝ) ≤ A.z := by exact_mod_cast A.hz
  exact onC_ok (h.trans (le_mul_of_one_le_right (by linarith) (val_one hp)))

end
end JesAudit.Reduced
