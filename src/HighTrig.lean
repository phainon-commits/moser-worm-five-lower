import RootPi

open Complex
open scoped BigOperators
noncomputable section
namespace MoserWorm.GlobalStrict.Four.HighTrig

def qpow (q : ℚ) : Nat → ℚ × ℚ
  | 0 => (1,0)
  | n+1 => (-(qpow q n).2*q, (qpow q n).1*q)

def sr (q : ℚ) : ℚ := ∑ i ∈ Finset.range 48, (qpow q i).1 / i.factorial
def si (q : ℚ) : ℚ := ∑ i ∈ Finset.range 48, (qpow q i).2 / i.factorial
def er (q : ℚ) : ℚ := q^48 / (Nat.factorial 48) * 2

def z (x : ℝ) : ℂ := (x : ℂ)*Complex.I

private theorem power (q : ℚ) (n : ℕ) :
    (z q ^ n).re = ((qpow q n).1 : ℝ) ∧ (z q ^ n).im = ((qpow q n).2 : ℝ) := by
  induction n with
  | zero => simp [qpow]
  | succ n ih =>
    rw [pow_succ]
    simp only [Complex.mul_re,Complex.mul_im,z,Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,zero_sub,zero_add,add_zero,sub_zero,
      Complex.neg_re,Complex.neg_im] at ih ⊢
    simp_all [qpow]
    <;> ring

private def pol (q : ℚ) : ℂ := ∑ i ∈ Finset.range 48, z q^i / i.factorial
private theorem pol_val (q : ℚ) : (pol q).re = (sr q : ℝ) ∧ (pol q).im = (si q : ℝ) := by
  constructor
  · simp only [pol,Complex.re_sum,sr,Rat.cast_sum,Rat.cast_div,Rat.cast_natCast]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.ofReal_natCast,Complex.div_ofReal_re,(power q i).1]
  · simp only [pol,Complex.im_sum,si,Rat.cast_sum,Rat.cast_div,Rat.cast_natCast]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.ofReal_natCast,Complex.div_ofReal_im,(power q i).2]

theorem trig_error (q : ℚ) (hq : (0 : ℝ) ≤ q) (hb : (q : ℝ)/49 ≤ 1/2) :
    |Real.cos (q : ℝ) - (sr q : ℝ)| ≤ (er q : ℝ) ∧
    |Real.sin (q : ℝ) - (si q : ℝ)| ≤ (er q : ℝ) := by
  have hn : ‖z q‖ = (q : ℝ) := by simp [z,abs_of_nonneg hq]
  have ht : ‖z q‖ / (48:ℕ).succ ≤ 1/2 := by rw [hn]; exact hb
  have he : ‖Complex.exp (z q)-pol q‖ ≤ (er q : ℝ) := by
    have h := Complex.exp_bound' (n:=48) (x:=z q) ht
    rw [hn] at h
    simpa [pol,er] using h
  have hr := (Complex.abs_re_le_norm (Complex.exp (z q)-pol q)).trans he
  have hi := (Complex.abs_im_le_norm (Complex.exp (z q)-pol q)).trans he
  rw [Complex.sub_re,(pol_val q).1,z,Complex.exp_ofReal_mul_I_re] at hr
  rw [Complex.sub_im,(pol_val q).2,z,Complex.exp_ofReal_mul_I_im] at hi
  exact ⟨hr,hi⟩

end MoserWorm.GlobalStrict.Four.HighTrig
