import JesAudit.Sieve

namespace JesAudit.Sieve

/-- A search for an integer j. Correctness never depends on how it was found. -/
def search (N z : ℕ) : ℕ → ℕ → ℕ
  | 0, lo => lo
  | k+1, lo =>
    let p := lo+2^k
    if p^z ≤ N then search N z k p else search N z k lo

def gap (cap z N : ℕ) : Bool :=
  if cap^z ≤ N then true else
    let j := search N z 12 0
    decide (j^z ≤ N ∧ N+(j+1) ≤ (j+1)^z)

set_option maxHeartbeats 9000000
set_option maxRecDepth 24000

theorem nine : (below 512 fun i =>
    below 8 fun k => gap 4096 9 ((8*i)^(10+k))) = true := by decide +kernel

theorem ten : (below 64 fun b =>
    below 9 fun k => gap 64 10 (b^(11+k))) = true := by decide +kernel

theorem eleven : (below 64 fun b =>
    below 10 fun k => gap 64 11 (b^(12+k))) = true := by decide +kernel

theorem gap_sound {N z a c cap : ℕ} (hz : 0 < z) (ha : 0 < a) (lt : a < c) (hc : c < cap)
    (eq : a+N=c^z) (test : gap cap z N = true) : False := by
  have h : N < c^z := by omega
  have low := h.trans (Nat.pow_lt_pow_left hc hz.ne')
  unfold gap at test
  rw [ite_eq_right (not_le.mpr low)] at test
  let j := search N z 12 0
  have aux : j^z ≤ N ∧ N+(j+1) ≤ (j+1)^z := of_decide_eq_true test
  have le : j+1 ≤ c := (Nat.pow_lt_pow_iff_left hz.ne').mp (aux.1.trans_lt h)
  have step : (j+1)^z+c ≤ c^z+(j+1) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz.ne'
    rw [pow_succ,pow_succ]
    have one : 1 ≤ (j+1)^k := Nat.one_le_pow k _ (by omega)
    nlinarith [Nat.mul_le_mul_right c (Nat.pow_le_pow_left le k)]
  omega

end JesAudit.Sieve
