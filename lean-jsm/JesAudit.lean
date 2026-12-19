import JesAudit.Unit
import JesAudit.Series

/-! Separate dependency statements for the two ranges of the hypotenuse
exponent. The single comparison in Comparison.lean treats both orderings. -/
namespace JesAudit

/-- Preliminary bounds for all common factors n.
    y=z+h in the notation of the article. -/
theorem large_exponents (input : DihedralInput)
    {a b c n x h z : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 5 ≤ c)
    (hn : 0 < n) (hx : 0 < x) (hh : 0 < h) (hxz : x < z) (hz : 9 ≤ z)
    (co : a.Coprime b) (pyth : a^2+b^2=c^2)
    (eq : (n*a)^x+(n*b)^(z+h)=(n*c)^z) :
    (x = 1 ∧ n = 1 ∧ z ≤ 11 ∧ c < 2^23) ∨
    (2 ≤ x ∧ z ≤ 14 ∧ c < 2^11) := by
  obtain ⟨A,_,_,cc,nn,xx,zz,_⟩ := normalize ha hb hc hn hx hh hxz hz co pyth eq
  simpa only [xx,nn,zz,cc] using A.finite_ranges (A.comparison input)


/-- No external enumeration is used for z ≥ 9. -/
theorem large_exclusion (input : DihedralInput)
    {a b c n x y z : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 5 ≤ c)
    (hn : 0 < n) (hx : 0 < x) (xz : x < z) (zy : z < y) (uy : y < 2*z) (hz : 9 ≤ z)
    (co : a.Coprime b) (pyth : a^2+b^2=c^2)
    (eq : (n*a)^x+(n*b)^y=(n*c)^z) : False := by
  have ee : (n*a)^x+(n*b)^(z+(y-z))=(n*c)^z := by rwa [Nat.add_sub_of_le zy.le]
  obtain ⟨A,aa,bb,cc,_,_,zz,hh⟩ :=
    normalize ha hb hc hn hx (Nat.sub_pos_of_lt zy) xz hz co pyth ee
  have hp : (A.u*A.d)^2+A.b^2=A.c^2 := by rwa [aa,bb,cc]
  have h := A.comparison input
  split at h
  · next e => exact A.no_unit hp (by omega) e.1 e.2 h
  · next e =>
      by_cases one : A.x=1
      · exact A.impossible_multiple one (fun ne => e ⟨one,ne⟩) h
      exact A.no_large_x hp (by have := A.hx; omega) h

private theorem ordered {A B C x y z : ℕ}
    (height : 9 ≤ z → DihedralInput)
    (series : z ≤ 8 → SeriesInput) (cover : z ≤ 8 → RootCoverage)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hx : 0 < x) (xy : x ≤ y) (hz : 0 < z)
    (py : A^2+B^2=C^2) (eq : A^x+B^y=C^z) :
    x=2 ∧ y=2 ∧ z=2 := by
  obtain ⟨n,a,b,c,hn,pa,pb,pc,rfl,rfl,rfl,co,py'⟩ := primitive ha hb hc py
  rcases order_exponents height pa pb pc hn hx xy hz co py' eq with done|⟨z2,xz,zy,uy⟩
  · exact done
  exfalso
  by_cases large : 9 ≤ z
  · obtain ⟨_,_,_,_,_,_,c5⟩ := triple_sizes pa pb py'
    exact large_exclusion (height large) pa pb c5 hn hx xz zy uy large co py' eq
  by_cases low : n*c < cutoff y z
  · exact small_bounded (cover (by omega)) ha hb (triple_sizes ha hb py).1 hx z2 (by omega) xz zy uy py eq low
  exact small_unbounded (series (by omega)) ha hb hc hx z2 (by omega) xz zy uy py eq (le_of_not_gt low)

private theorem by_range {A B C x y z : ℕ}
    (height : 9 ≤ z → DihedralInput)
    (series : z ≤ 8 → SeriesInput) (cover : z ≤ 8 → RootCoverage)
    (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (py : A^2+B^2=C^2) (eq : A^x+B^y=C^z) :
    x=2 ∧ y=2 ∧ z=2 := by
  rcases le_total x y with xy | yx
  · exact ordered height series cover ha hb hc hx xy hz py eq
  rw [add_comm] at py eq
  obtain ⟨h1,h2,h3⟩ := ordered height series cover hb ha hc hy yx hz py eq
  exact ⟨h2,h1,h3⟩


/-- This range uses no analytic height comparison. -/
theorem jesmanowicz_small (series : SeriesInput) (cover : RootCoverage)
    {A B C x y z : ℕ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z) (small : z ≤ 8)
    (py : A^2+B^2=C^2) (eq : A^x+B^y=C^z) :
    x=2 ∧ y=2 ∧ z=2 :=
  by_range (fun h => False.elim (by omega)) (fun _ => series) (fun _ => cover)
    ha hb hc hx hy hz py eq

/-- No finite search or series bound is assumed in this range. -/
theorem jesmanowicz_large (height : DihedralInput)
    {A B C x y z : ℕ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hx : 0 < x) (hy : 0 < y) (large : 9 ≤ z)
    (py : A^2+B^2=C^2) (eq : A^x+B^y=C^z) : False := by
  have e := by_range (fun _ => height) (fun h => False.elim (by omega))
    (fun h => False.elim (by omega)) ha hb hc hx hy (show 0 < z by omega) py eq
  omega

/-- All positive triples and exponents, with the remaining inputs explicit. -/
theorem jesmanowicz (height : DihedralInput) (series : SeriesInput) (cover : RootCoverage)
    {A B C x y z : ℕ} (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (py : A^2+B^2=C^2) (eq : A^x+B^y=C^z) :
    x=2 ∧ y=2 ∧ z=2 := by
  by_cases h : z ≤ 8
  · exact jesmanowicz_small series cover ha hb hc hx hy hz h py eq
  exact (jesmanowicz_large height ha hb hc hx hy (by omega) py eq).elim

end JesAudit

#check JesAudit.jesmanowicz_small
#check JesAudit.jesmanowicz_large
#check JesAudit.jesmanowicz
#print axioms JesAudit.reverse_small
#print axioms JesAudit.reverse_large
#print axioms JesAudit.jesmanowicz_small
#print axioms JesAudit.jesmanowicz_large
#print axioms JesAudit.jesmanowicz
#print axioms JesAudit.large_exclusion
#print axioms JesAudit.Sieve.checked
#print axioms JesAudit.Sieve.nine
#print axioms JesAudit.margins
#print axioms JesAudit.hitTests
#print axioms JesAudit.order_exponents
#print axioms JesAudit.isolated_formula
#print axioms JesAudit.orderThirtyIntegral
#print axioms JesAudit.integral_three_zero
#print axioms JesAudit.pair_increment
#print axioms JesAudit.long_three_base
#print axioms JesAudit.tight_coefficient
