import Strictness
import Coverage.Real
open Complex MoserWorm Set
namespace FifthStrict.Root

def quarter : ℚ := 226375608064910089 / (4*72057594037927936)
def qpow : Nat → ℚ × ℚ
  | 0 => (1,0)
  | n+1 => (-(qpow n).2*quarter, (qpow n).1*quarter)
def sr : ℚ := ∑ i ∈ Finset.range 24, (qpow i).1 / i.factorial
def si : ℚ := ∑ i ∈ Finset.range 24, (qpow i).2 / i.factorial
def er : ℚ := quarter^24 / (Nat.factorial 24) * 2
theorem signProof : sr + 2*er < si := by decide +kernel
noncomputable def x : ℝ := quarter
noncomputable def z : ℂ := (x : ℂ)*Complex.I
private theorem power (n) : (z^n).re = ((qpow n).1 : ℝ) ∧ (z^n).im = ((qpow n).2 : ℝ) := by
  induction n with
  | zero => simp [qpow]
  | succ n ih =>
    rw [pow_succ]
    simp only [Complex.mul_re,Complex.mul_im, z, Complex.ofReal_re,Complex.ofReal_im,
      Complex.I_re,Complex.I_im,mul_zero,zero_mul,mul_one,zero_sub,zero_add,add_zero,sub_zero,
      Complex.neg_re,Complex.neg_im] at ih ⊢
    simp_all [qpow,x]
    <;> ring
private noncomputable def pol : ℂ := ∑ i ∈ Finset.range 24, z^i / i.factorial
private theorem poly_val : pol.re = (sr : ℝ) ∧ pol.im = (si : ℝ) := by
  constructor
  · simp only [pol,Complex.re_sum,sr,Rat.cast_sum,Rat.cast_div,Rat.cast_natCast]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_re, (power i).1]
  · simp only [pol,Complex.im_sum,si,Rat.cast_sum,Rat.cast_div,Rat.cast_natCast]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← Complex.ofReal_natCast, Complex.div_ofReal_im, (power i).2]

theorem pi_le_native : Real.pi ≤ (226375608064910089 : ℝ) / 72057594037927936 := by
  have hx : 0 ≤ x := by norm_num [x,quarter]
  have hn : ‖z‖ = x := by simp [z, abs_of_nonneg hx]
  have ht : ‖z‖ / (24 : ℕ).succ ≤ 1 / 2 := by rw [hn]; norm_num [x,quarter]
  have he : ‖Complex.exp z - pol‖ ≤ (er : ℝ) := by
    have h := Complex.exp_bound' (n:=24) (x:=z) ht
    rw [hn] at h
    simpa [pol,er,x] using h
  have hre := (Complex.abs_re_le_norm (Complex.exp z - pol)).trans he
  have him := (Complex.abs_im_le_norm (Complex.exp z - pol)).trans he
  rw [Complex.sub_re,poly_val.1,z,Complex.exp_ofReal_mul_I_re] at hre
  rw [Complex.sub_im,poly_val.2,z,Complex.exp_ofReal_mul_I_im] at him
  have hs : (sr:ℝ)+2*(er:ℝ) < (si:ℝ) := by exact_mod_cast signProof
  have hc : Real.cos x < Real.sin x := by linarith [(abs_le.mp hre).2,(abs_le.mp him).1]
  by_contra! h
  have hxpi : x ≤ Real.pi/4 := by unfold x quarter; push_cast; linarith
  have h1 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ x)
    (by linarith [Real.pi_pos] : Real.pi/4 ≤ Real.pi/2) hxpi
  have h2 := Real.cos_le_cos_of_nonneg_of_le_pi hx (by linarith [Real.pi_pos] : Real.pi/4 ≤ Real.pi) hxpi
  rw [Real.sin_pi_div_four] at h1
  rw [Real.cos_pi_div_four] at h2
  linarith
#print axioms pi_le_native
end FifthStrict.Root
