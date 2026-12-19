import JesAudit.Gain

/- Pointwise lower envelopes, before integration against du/u².
   No valuation axiom or model of local fields is imported here. -/
namespace JesAudit
noncomputable section
set_option maxHeartbeats 900000

def I₁ (c x : ℝ) := min (x/2) (c-x/2)
def I₂ (c d x : ℝ) := min (min x d) (2*c-x)
def paired (q c d x : ℝ) :=
  min (min (x/2+c/q) (x/2+d+1/q)) (min (3*x/2+2/q) (d-x/2+(c+1)/q))

def J (p e f : ℝ) := min (min (e/p) (f+1/p)) (min (2/p) (f+(e+1)/p))

theorem pair_zero (q c d : ℝ) : paired q c d 0 = J q c d := by
  simp [paired,J]

theorem one_increment {c x k y : ℝ} :
    I₁ c x + I₁ k y ≤ I₁ (c+k) (x+y) := by
  unfold I₁
  exact le_min (by linarith [min_le_left (x/2) (c-x/2),min_le_left (y/2) (k-y/2)])
    (by linarith [min_le_right (x/2) (c-x/2),min_le_right (y/2) (k-y/2)])

theorem two_increment {c d x k y : ℝ} :
    I₂ c d x + I₂ k k y ≤ I₂ (c+k) (d+k) (x+y) := by
  unfold I₂
  have h1 := min_le_left (min x d) (2*c-x)
  have h2 := min_le_left (min y k) (2*k-y)
  apply le_min
  · exact le_min (by linarith [min_le_left x d,min_le_left y k])
      (by linarith [min_le_right x d,min_le_right y k])
  · linarith [min_le_right (min x d) (2*c-x),min_le_right (min y k) (2*k-y)]

/-- The paired test dominates the two isolated increments.
    The specializations q = 2 and q = 3 use the same inequality. -/
theorem pair_increment {q c d x k y : ℝ} (hq : 1 ≤ q) (hk : 0 ≤ k) (hy : y ≤ k) :
    paired q c d x + (I₂ k k y + I₁ k (q*y)/q) ≤
    paired q (c+k) (d+k) (x+y) := by
  have hq' : 0 < q := by linarith
  let A := paired q c d x
  have a : A ≤ x/2+c/q := (min_le_left _ _).trans (min_le_left _ _)
  have b : A ≤ x/2+d+1/q := (min_le_left _ _).trans (min_le_right _ _)
  have e : A ≤ 3*x/2+2/q := (min_le_right _ _).trans (min_le_left _ _)
  have f : A ≤ d-x/2+(c+1)/q := (min_le_right _ _).trans (min_le_right _ _)
  have g : I₂ k k y ≤ y := (min_le_left _ _).trans (min_le_left _ _)
  have i : I₁ k (q*y)/q ≤ y/2 := by
    apply (div_le_iff₀ hq').mpr
    exact (min_le_left _ _).trans_eq (by ring)
  have j : I₁ k (q*y)/q ≤ k/q-y/2 := by
    apply (div_le_iff₀ hq').mpr
    exact (min_le_right _ _).trans_eq (by field_simp)
  have l : k/q ≤ k := div_le_self hk hq
  change A + _ ≤ _
  unfold paired
  rw [show (c+k+1)/q = (c+1)/q+k/q by ring, add_div c k q]
  refine le_min (le_min ?_ ?_) (le_min ?_ ?_) <;> linarith

/-- Breakpoints used in the exceptional payment at 2. -/
theorem pair_seed {u : ℝ} (lo : 1 ≤ u) (_hi : u ≤ 2) :
    paired 2 3 1 (7*u/8) = min (3/2 + 7*u/16) (3 - 7*u/16) := by
  unfold paired
  have he : 7*u/8/2 + 3/2 ≤ 3*(7*u/8)/2+2/2 := by linarith
  have hs : 7*u/8/2+1+1/2 = 7*u/8/2+3/2 := by ring
  rw [hs,min_self,← min_assoc,min_eq_left he]
  congr 1 <;> ring

theorem upper_slot {u : ℝ} (lo : 1 ≤ u) :
    I₁ 3 (4*(7*u/8))/4 = 3/4 - 7*u/16 := by
  unfold I₁
  rw [min_eq_right (by linarith)]
  ring

theorem pair_thirty {u : ℝ} (lo : 1 ≤ u) :
    paired 2 16 14 (8*u) = min (8+4*u) (45/2-4*u) := by
  unfold paired
  rw [min_eq_left (by linarith : 8*u/2+16/2 ≤ 8*u/2+14+1/2),
      ← min_assoc,min_eq_left (by linarith : 8*u/2+16/2 ≤ 3*(8*u)/2+2/2)]
  congr 1 <;> ring

theorem upper_thirty {u : ℝ} (lo : 4 ≤ u) :
    I₁ 16 (8*u) = 16-4*u := by
  unfold I₁
  rw [min_eq_right (by linarith)]
  ring

end
end JesAudit
