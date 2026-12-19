import JesAudit.Coverage

namespace JesAudit
open Real
noncomputable section
set_option maxHeartbeats 1300000

def poly {K : Type} [CommRing K] (A B C : K) (terms : List (ℤ × ℕ × ℕ × ℕ)) :=
  (terms.map fun t =>
    (t.1 : K)*A^t.2.2.2*B^t.2.2.1*C^(t.2.1-t.2.2.1-t.2.2.2)).sum

lemma cast_poly (A B C : ℕ) (ts : List (ℤ × ℕ × ℕ × ℕ)) :
    ((poly (A:ℤ) B C ts : ℤ) : ℝ) = poly (A:ℝ) B C ts := by
  induction ts with
  | nil => simp [poly]
  | cons p ts ih =>
    unfold poly at *
    simp only [List.map_cons,List.sum_cons,Int.cast_add]
    rw [ih]
    simp only [Int.cast_mul,Int.cast_pow,Int.cast_natCast,Int.cast_id]

def Record.radius (R : Record) : ℝ := R.q/2^22
def Record.head (R : Record) : ℝ := R.leading / (R.denom:ℝ)
def Record.tail (R : Record) : ℝ := R.error/2^128

/-- A real-variable assertion about the 140 specific polynomials. The leading
    contribution is normalized at q, and the error is rounded upwards. -/
def SeriesInput : Prop :=
  ∀ R ∈ records, ∀ A B C w : ℝ, 0 < A → 0 < B → 0 < C →
    (cutoff R.y R.z : ℝ) ≤ C → A^2+B^2=C^2 → A^R.x+B^R.y=C^R.z →
    0 < w → w ≤ R.radius → w^R.D = B/C →
    |poly A B C R.terms - R.head * (w/R.radius)^R.s| ≤ R.tail * (w/R.radius)^R.s

theorem row_bounds {R : Record} (hr : R ∈ records) :
    0 < R.radius ∧ 0 < R.Y ∧ 0 < R.D ∧ R.D*R.y = R.Y*(R.y-R.z) ∧
    1 ≤ R.radius^R.Y * (cutoff R.y R.z : ℝ) ∧
    R.tail < |R.head| ∧ |R.head| + R.tail < 1 := by
  have gd := List.all_eq_true.mp margins R hr
  unfold goodRow at gd
  obtain ⟨_,_,q,_,d,y,D,e,cap,lo,hi⟩ := of_decide_eq_true gd
  have qa : 0 < R.radius := by unfold Record.radius; positivity
  refine ⟨qa,y,D,e,?_,?_⟩
  · unfold Record.radius
    rw [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity),one_mul]
    exact_mod_cast cap
  have cast : |(R.leading:ℝ)| = (R.leading.natAbs:ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs,Int.cast_natCast]
  unfold Record.head Record.tail
  rw [abs_div,cast,abs_of_pos (by positivity : 0 < (R.denom:ℝ))]
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    exact_mod_cast lo
  · have h : (R.leading.natAbs:ℝ)*2^128 + R.error*(R.denom:ℝ) < R.denom* (2:ℝ)^128 := by
      exact_mod_cast hi
    field_simp
    linarith

lemma near_integer {P : ℤ} {H E t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1)
    (lo : E < |H|) (hi : |H|+E < 1) (est : |(P:ℝ)-H*t| ≤ E*t) : False := by
  have exactH : |H*t| = |H| * t := by rw [abs_mul,abs_of_pos t0]
  have nonzero : P ≠ 0 := by
    intro hp
    rw [hp,Int.cast_zero,zero_sub,abs_neg,exactH] at est
    exact (not_le.mpr (mul_lt_mul_of_pos_right lo t0)) est
  have diff := abs_sub_abs_le_abs_sub (P:ℝ) (H*t)
  have lb : (1:ℝ) ≤ |(P:ℝ)| := by exact_mod_cast Int.one_le_abs nonzero
  rw [exactH] at diff
  linarith [mul_lt_mul_of_pos_right hi t0]

lemma get_w {R : Record} (hr : R ∈ records) {B C : ℝ} (hb : 0 < B) (hc : 0 < C)
    (bound : (cutoff R.y R.z : ℝ) ≤ C) (zy : R.z < R.y) (eq : B^R.y < C^R.z) :
    ∃ w : ℝ, 0 < w ∧ w ≤ R.radius ∧ w^R.D=B/C := by
  obtain ⟨q,y,d,e,cap,_⟩ := row_bounds hr
  let w := (B/C) ^ (R.D:ℝ)⁻¹
  have wp : 0 < w := rpow_pos_of_pos (by positivity) _
  have wd : w^R.D=B/C := rpow_inv_natCast_pow (by positivity) d.ne'
  have h : (w^R.Y*C)^(R.y-R.z) < 1 := by
    rw [mul_pow,← pow_mul,← e,pow_mul,wd,div_pow,div_mul_eq_mul_div,
      div_lt_iff₀ (by positivity),one_mul]
    have h1 := mul_lt_mul_of_pos_right eq (pow_pos hc (R.y-R.z))
    rwa [← pow_add,Nat.add_sub_of_le zy.le] at h1
  have lt : w^R.Y*C < 1 := by
    by_contra! bad
    exact (not_lt_of_ge (one_le_pow₀ bad)) h
  have g := cap.trans (mul_le_mul_of_nonneg_left bound (pow_pos q R.Y).le)
  have f := lt.trans_le g
  exact ⟨w,wp,((pow_lt_pow_iff_left₀ wp.le q.le y.ne').mp (lt_of_mul_lt_mul_right f hc.le)).le,wd⟩

theorem small_unbounded (input : SeriesInput) {A B C x y z : ℕ}
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hx : 0 < x) (hz : 2 ≤ z) (uz : z ≤ 8) (xz : x < z) (zy : z < y) (uy : y < 2*z)
    (py : A^2+B^2=C^2) (eq : A^x+B^y=C^z) (cap : cutoff y z ≤ C) : False := by
  obtain ⟨R,hr,rfl,rfl,rfl⟩ := has_record hx hz uz xz zy uy
  have h : (B:ℝ)^R.y < (C:ℝ)^R.z := by
    exact_mod_cast (show B^R.y < C^R.z by rw [← eq]; exact Nat.lt_add_of_pos_left (pow_pos ha _))
  obtain ⟨w,wp,wq,wd⟩ := get_w hr (by positivity) (by positivity) (by exact_mod_cast cap) zy h
  have est := input R hr A B C w (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast cap) (by exact_mod_cast py) (by exact_mod_cast eq) wp wq wd
  rw [← cast_poly] at est
  obtain ⟨q,_,_,_,_,lo,hi⟩ := row_bounds hr
  exact near_integer (pow_pos (div_pos wp q) _) (pow_le_one₀ (div_pos wp q).le
    ((div_le_one q).mpr wq)) lo hi est

end
end JesAudit
