import CommonHull
open Set Complex MoserWorm
namespace FifthStrict.Inner

abbrev PQ := ℚ × ℚ
structure Rect where
  lx : ℚ
  ux : ℚ
  ly : ℚ
  uy : ℚ

def cornerQ (r : Rect) (a b : Bool) : PQ := (if a then r.ux else r.lx, if b then r.uy else r.ly)
def detQ (a b c : PQ) := (b.1-a.1)*(c.2-a.2)-(b.2-a.2)*(c.1-a.1)
noncomputable def plane (p : PQ) : ℂ := ⟨(p.1:ℝ),(p.2:ℝ)⟩
structure Triple where
  i : Fin 13
  j : Fin 13
  k : Fin 13

def triCheck (f : Fin 13 → PQ) (p : PQ) (u : Triple) : Prop :=
  let a := f u.i; let b := f u.j; let c := f u.k
  let d := detQ a b c; let s := detQ p b c; let t := detQ a p c; let w := detQ a b p
  0 < d ∧ 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ w ∧ s+t+w=d ∧
    s*a.1+t*b.1+w*c.1=d*p.1 ∧ s*a.2+t*b.2+w*c.2=d*p.2
instance (f p u) : Decidable (triCheck f p u) := by unfold triCheck; infer_instance

theorem triCheck_sound (f p u) (h : triCheck f p u) :
    plane p ∈ convexHull ℝ (range (fun k => plane (f k))) := by
  let a := f u.i; let b := f u.j; let c := f u.k
  let d : ℝ := detQ a b c
  let s : ℝ := detQ p b c
  let t : ℝ := detQ a p c
  let w : ℝ := detQ a b p
  obtain ⟨hd,hs,ht,hw,hm,hx,hy⟩ := h
  have pos : 0 < d := by dsimp only [a,b,c,d,s,t,w]; exact_mod_cast hd
  have nn : 0 ≤ s ∧ 0 ≤ t ∧ 0 ≤ w := by
    exact ⟨by dsimp only [a,b,c,d,s,t,w]; exact_mod_cast hs,by dsimp only [a,b,c,d,s,t,w]; exact_mod_cast ht,by dsimp only [a,b,c,d,s,t,w]; exact_mod_cast hw⟩
  have sum : s+t+w=d := by dsimp only [a,b,c,d,s,t,w]; exact_mod_cast hm
  have x : s*(a.1:ℝ)+t*(b.1:ℝ)+w*(c.1:ℝ)=d*(p.1:ℝ) := by dsimp only [a,b,c,d,s,t,w]; exact_mod_cast hx
  have y : s*(a.2:ℝ)+t*(b.2:ℝ)+w*(c.2:ℝ)=d*(p.2:ℝ) := by dsimp only [a,b,c,d,s,t,w]; exact_mod_cast hy
  apply mem_convexHull_of_exists_fintype ![s/d,t/d,w/d] ![plane a,plane b,plane c]
  · intro i; fin_cases i
    · exact div_nonneg nn.1 pos.le
    · exact div_nonneg nn.2.1 pos.le
    · exact div_nonneg nn.2.2 pos.le
  · simp [Fin.sum_univ_three,Matrix.cons_val_two]
    field_simp; linarith
  · intro i; fin_cases i
    · exact mem_range_self u.i
    · exact mem_range_self u.j
    · exact mem_range_self u.k
  · simp only [Fin.sum_univ_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
    apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.smul_re,Complex.smul_im,smul_eq_mul,plane]
    all_goals field_simp
    · nlinarith [x]
    · nlinarith [y]

def insideRect (r : Rect) (z : ℂ) : Prop :=
  z.re ∈ Icc (r.lx:ℝ) (r.ux:ℝ) ∧ z.im ∈ Icc (r.ly:ℝ) (r.uy:ℝ)

theorem inner_of_corners (r : Fin 13 → Rect) (p : PQ)
    (cert : Bool → Bool → Triple)
    (checked : ∀ a b, triCheck (fun i => cornerQ (r i) a b) p (cert a b))
    {K : Set ℂ} (hc : Convex ℝ K) (closed : IsClosed K)
    (v : Fin 13 → ℂ) (hv : ∀ i, v i ∈ K) (box : ∀ i, insideRect (r i) (v i)) :
    plane p ∈ K := by
  apply CommonHull.belongs_to_every_selection hc closed
    (fun i => (r i).lx) (fun i => (r i).ux) (fun i => (r i).ly) (fun i => (r i).uy)
    v hv (fun i => (box i).1) (fun i => (box i).2)
  intro a b
  have h := triCheck_sound _ _ _ (checked a b)
  cases a <;> cases b <;> exact h
#print axioms inner_of_corners
end FifthStrict.Inner
