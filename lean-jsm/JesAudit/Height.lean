import JesAudit.Sum

namespace JesAudit.Reduced
open Real Finset
noncomputable section
set_option maxHeartbeats 1300000
variable (A : Reduced)

/-- The external analytic input for the order (U,W,-V).
    All terms on the left are explicit sums over natural prime factors. -/
def Ordinary : Prop := ∃ X Z : ℝ, Arch A.β X Z ∧
    A.U + A.D + A.B + A.C < rhs (A.z * log A.c) Z

/-- The input for (U,-V,W), used only for x=n=1. -/
def Exchanged : Prop := ∃ X Z : ℝ, Arch A.β X Z ∧
    A.U + A.B' + A.C' < rhs (A.z * log A.c) Z

lemma corrections (q : ℝ) :
    adj A.u q + adj A.d q + adj A.b q = q*log 2 - ell*log 3 := by
  rw [adj_add A.cop,adj_add A.copB,adj_all A.has2 A.has3]

theorem ordinary_height (spec : A.Ordinary) :
    (s₀+t-1/6)*(A.z * log A.c) < 0.280 + (A.I*log A.u + A.K*log A.d) := by
  obtain ⟨X,Z,H,h⟩ := spec
  apply first_bound H A.beta_small
  have hi := A.costU 0.20 (by linarith [A.I_val])
  have hr := congrArg (fun a => t*a) A.log_balance
  linarith only [hi,A.costD,A.costB,A.costC,A.corrections 0.20,hr,h]

theorem exchanged_height (hx : A.x = 1) (hn : A.n = 1) (spec : A.Exchanged) :
    (s₁+t-1/6)*(A.z * log A.c) < 0.147 + r₀*log A.u := by
  obtain ⟨X,Z,H,h⟩ := spec
  apply last_bound H (A.beta_tiny hx)
  have he : A.I = r₀ := by simp [I,hx]
  have hd : A.d = 1 := by simp [A.one_d hx,hn]
  have hi := A.costU 0.293 (by rw [he]; norm_num [r₀])
  rw [he] at hi
  have hc := A.corrections 0.293
  have h1 : adj A.d 0.293 = 0 := by norm_num [hd,adj,oneAt]
  rw [h1] at hc
  have hb := A.log_balance
  rw [hn,Nat.cast_one,log_one,mul_zero,zero_add] at hb
  have hr := congrArg (fun a => s₁*a) hb
  linarith only [hi,A.costB',A.costC',hc,hr,h]

lemma z9 : (9:ℝ) ≤ A.z := by exact_mod_cast A.hz

theorem impossible_multiple (hx : A.x = 1) (hn : A.n ≠ 1) (spec : A.Ordinary) : False := by
  have h := A.ordinary_height spec
  simp only [I,K,hx,↓reduceIte] at h
  apply no_multiple A.z9 _ A.leC A.leUD h
  rw [A.one_d hx,Nat.cast_pow,log_pow]
  have hc : (8:ℝ) ≤ ↑(A.z-1:ℕ) := by
    exact_mod_cast (show 8 ≤ A.z-1 by have := A.hz; omega)
  have hl : log 2 ≤ log A.n :=
    log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ A.n by have := A.hn; omega))
  exact mul_le_mul hc hl (by linarith [log_two_gt_d9]) (by positivity)

lemma cast_limit (k : ℕ) (h : log A.c < k * log 2) : A.c < 2^k := by
  have hv : log A.c < log ((2:ℝ)^k) := by rw [log_pow]; exact h
  have hc := A.cpos
  have ht := (log_lt_log_iff (by positivity : (0:ℝ)<A.c) (by positivity)).mp hv
  exact_mod_cast ht

theorem first_range (hx : A.x ≠ 1) (spec : A.Ordinary) :
    A.z ≤ 14 ∧ A.c < 2^11 := by
  have h := A.ordinary_height spec
  simp only [I,hx,↓reduceIte] at h
  have hk : A.K ≤ 0.247 := by unfold K; split_ifs <;> norm_num
  have hk9 : (A.z:ℝ) < 10 → A.K ≤ 0.13 := by
    intro he
    have ht : A.z < 10 := by exact_mod_cast he
    have hz : A.z = 9 := by have := A.hz; omega
    have ne : A.z ≠ 2*A.x := by omega
    simp [K,hx,ne]
  obtain ⟨hz,hc⟩ := other_range A.z9 A.leC A.leUD A.u0 A.d0 hk hk9 h
  have : A.z < 15 := by exact_mod_cast hz
  exact ⟨by omega,A.cast_limit 11 (by push_cast; exact hc)⟩

theorem last_range (hx : A.x = 1) (hn : A.n = 1) (spec : A.Exchanged) :
    A.z ≤ 11 ∧ A.c < 2^23 := by
  obtain ⟨hz,hc⟩ := unit_range A.z9 A.leC (by linarith [A.leUD,A.d0] : log A.u ≤ log A.c)
    (A.exchanged_height hx hn spec)
  have : A.z < 12 := by exact_mod_cast hz
  exact ⟨by omega,A.cast_limit 23 (by push_cast; exact hc)⟩

/-- The full reduction on pages 6--10, conditional on the stated spectral comparison. -/
theorem finite_ranges
    (input : if A.x = 1 ∧ A.n = 1 then A.Exchanged else A.Ordinary) :
    (A.x = 1 ∧ A.n = 1 ∧ A.z ≤ 11 ∧ A.c < 2^23) ∨
    (2 ≤ A.x ∧ A.z ≤ 14 ∧ A.c < 2^11) := by
  split at input
  · next h => exact Or.inl ⟨h.1,h.2,A.last_range h.1 h.2 input⟩
  · next h =>
      by_cases hx : A.x = 1
      · exact (A.impossible_multiple hx (fun hn => h ⟨hx,hn⟩) input).elim
      exact Or.inr ⟨by have := A.hx; omega,A.first_range hx input⟩

end
end JesAudit.Reduced
