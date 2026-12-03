import ProjectionBounds
import UpperRadicals
import LastKernels
import HighTrig

open MoserWorm Complex Set
noncomputable section
namespace MoserWorm.GlobalStrict.Four.LastRect

structure I where
  lo : ℚ
  hi : ℚ
def Ok (a : I) (x : ℝ) := (a.lo : ℝ) ≤ x ∧ x ≤ (a.hi : ℝ)
def pt (q : ℚ) : I := ⟨q,q⟩
def add (a b : I) : I := ⟨a.lo+b.lo,a.hi+b.hi⟩
def neg (a : I) : I := ⟨-a.hi,-a.lo⟩
def sub (a b : I) : I := add a (neg b)
def mul (a b : I) : I :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩
def scl (a : I) (b : ℚ) : I := mul a (pt b)

theorem cast_le {a b : ℚ} (h : a≤b) : (a:ℝ)≤(b:ℝ) := by exact_mod_cast h
theorem cast_min (a b : ℚ) : ((min a b:ℚ):ℝ)=min (a:ℝ) (b:ℝ) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h,min_eq_left (cast_le h)]
  · rw [min_eq_right h,min_eq_right (cast_le h)]
theorem cast_max (a b : ℚ) : ((max a b:ℚ):ℝ)=max (a:ℝ) (b:ℝ) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h,max_eq_right (cast_le h)]
  · rw [max_eq_left h,max_eq_left (cast_le h)]

theorem pt_ok (q : ℚ) : Ok (pt q) (q:ℝ) := ⟨le_rfl,le_rfl⟩
theorem add_ok {a b x y} (ha : Ok a x) (hb : Ok b y) : Ok (add a b) (x+y) := by
  unfold Ok add
  push_cast
  exact ⟨add_le_add ha.1 hb.1,add_le_add ha.2 hb.2⟩
theorem neg_ok {a x} (ha : Ok a x) : Ok (neg a) (-x) := by
  unfold Ok neg
  push_cast
  exact ⟨neg_le_neg ha.2,neg_le_neg ha.1⟩
theorem sub_ok {a b x y} (ha : Ok a x) (hb : Ok b y) : Ok (sub a b) (x-y) := by
  simpa only [sub,sub_eq_add_neg] using add_ok ha (neg_ok hb)
theorem mul_ok {a b x y} (ha : Ok a x) (hb : Ok b y) : Ok (mul a b) (x*y) := by
  have h1 := mul_in_endpoint_range (a.lo:ℝ) (show y ∈ Icc (b.lo:ℝ) (b.hi:ℝ) from hb)
  have h2 := mul_in_endpoint_range (a.hi:ℝ) (show y ∈ Icc (b.lo:ℝ) (b.hi:ℝ) from hb)
  have h3 := mul_in_endpoint_range y (show x ∈ Icc (a.lo:ℝ) (a.hi:ℝ) from ha)
  unfold Ok mul
  simp only [cast_min,cast_max,Rat.cast_mul]
  constructor
  · rw [mul_comm x y]
    exact (le_min ((min_le_left _ _).trans (by simpa [mul_comm] using h1.1))
      ((min_le_right _ _).trans (by simpa [mul_comm] using h2.1))).trans h3.1
  · rw [mul_comm x y]
    exact h3.2.trans (max_le ((by simpa [mul_comm] using h1.2 : _ ≤ max (a.lo*b.lo:ℝ) (a.lo*b.hi:ℝ)).trans (le_max_left _ _))
      ((by simpa [mul_comm] using h2.2 : _ ≤ max (a.hi*b.lo:ℝ) (a.hi*b.hi:ℝ)).trans (le_max_right _ _)))
theorem scl_ok {a x} (ha : Ok a x) (b : ℚ) : Ok (scl a b) (x*(b:ℝ)) :=
  mul_ok ha (pt_ok b)

def boxOk (xy : I×I) (z : ℂ) : Prop := Ok xy.1 z.re ∧ Ok xy.2 z.im
def Turn (c s : I) (v : I×I) : I×I :=
  (sub (mul c v.1) (mul s v.2),add (mul s v.1) (mul c v.2))
def Spin (a : ℝ) : ℂ := Complex.exp ((a:ℂ)*Complex.I)

theorem turn_ok {c s : I} {a : ℝ} {v : I×I} {z : ℂ}
    (hc : Ok c (Real.cos a)) (hs : Ok s (Real.sin a)) (hv : boxOk v z) :
    boxOk (Turn c s v) (Spin a*z) := by
  unfold boxOk Turn Spin
  simp only [Complex.mul_re,Complex.mul_im,Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  exact ⟨sub_ok (mul_ok hc hv.1) (mul_ok hs hv.2),by
    simpa only [add_comm] using add_ok (mul_ok hs hv.1) (mul_ok hc hv.2)⟩

end MoserWorm.GlobalStrict.Four.LastRect
