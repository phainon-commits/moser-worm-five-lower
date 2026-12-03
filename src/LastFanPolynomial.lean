import LastRectBinding
import KellerBridge

open MoserWorm Complex Set
open scoped BigOperators
noncomputable section
namespace MoserWorm.GlobalStrict.Four.LastFan
open LastRect

abbrev V := Fin 13
abbrev Key := V × V
abbrev P := List (Key × I)
abbrev RP := List (Key × ℝ)
abbrev L := List (V × I)
abbrev RL := List (V × ℝ)

def lin (z : V → ℝ) (q : RL) : ℝ := (q.map fun t => t.2*z t.1).sum
def ev (z : V → ℝ) (q : RP) : ℝ := (q.map fun t => t.2*(z t.1.1*z t.1.2)).sum

def encl (p : P) (q : RP) : Prop := List.Forall₂ (fun t u => t.1=u.1 ∧ Ok t.2 u.2) p q
def linEncl (p : L) (q : RL) : Prop := List.Forall₂ (fun t u => t.1=u.1 ∧ Ok t.2 u.2) p q

def key (i j : V) : Key := if i≤j then (i,j) else (j,i)
theorem key_eval (z : V→ℝ) (i j : V) : z (key i j).1*z (key i j).2=z i*z j := by
  unfold key
  split <;> simp [mul_comm]

def product (p q : L) : P :=
  p.flatMap fun a => q.map fun b => (key a.1 b.1,mul a.2 b.2)
def productR (p q : RL) : RP :=
  p.flatMap fun a => q.map fun b => (key a.1 b.1,a.2*b.2)

theorem encl_append {a b : P} {x y : RP} (ha : encl a x) (hb : encl b y) :
    encl (a++b) (x++y) := by
  unfold encl at *
  induction ha with
  | nil => exact hb
  | cons h _ ih => exact List.Forall₂.cons h ih

theorem product_encl {p q : L} {u v : RL} (h1 : linEncl p u) (h2 : linEncl q v) :
    encl (product p q) (productR u v) := by
  have row (a : V×I) (b : V×ℝ) (h : a.1=b.1 ∧ Ok a.2 b.2) :
    encl (q.map fun t => (key a.1 t.1,mul a.2 t.2))
      (v.map fun t => (key b.1 t.1,b.2*t.2)) := by
    induction h2 with
    | nil => exact List.Forall₂.nil
    | cons hj _ ih =>
      exact List.Forall₂.cons ⟨by dsimp; rw [h.1,hj.1],mul_ok h.2 hj.2⟩ ih
  induction h1 with
  | nil => exact List.Forall₂.nil
  | cons h _ ih => exact encl_append (row _ _ h) ih

theorem ev_append (z) (p q : RP) : ev z (p++q)=ev z p+ev z q := by
  simp [ev]
theorem ev_cons (z) (t : Key×ℝ) (q : RP) :
    ev z (t::q)=t.2*(z t.1.1*z t.1.2)+ev z q := rfl
theorem lin_cons (z) (t : V×ℝ) (q : RL) :
    lin z (t::q)=t.2*z t.1+lin z q := rfl

theorem ev_product (z : V→ℝ) (p q : RL) :
    ev z (productR p q)=lin z p*lin z q := by
  have row (a : V×ℝ) (q : RL) :
    ev z (q.map fun b => (key a.1 b.1,a.2*b.2)) = a.2*z a.1*lin z q := by
    induction q with
    | nil => simp [ev,lin]
    | cons b q ih =>
      simp only [List.map_cons,ev_cons,lin_cons,key_eval,ih]
      ring
  induction p with
  | nil => simp [ev,productR,lin]
  | cons a p ih =>
    simp only [productR,List.flatMap_cons,ev_append,lin_cons] at ih ⊢
    rw [row,ih]
    ring

def scaleP (a : ℚ) (p : P) : P := p.map fun t => (t.1,scl t.2 a)
def scaleR (a : ℝ) (p : RP) : RP := p.map fun t => (t.1,t.2*a)
theorem scale_encl (a : ℚ) {p : P} {q : RP} (h : encl p q) :
    encl (scaleP a p) (scaleR a q) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons h _ ih => exact List.Forall₂.cons ⟨h.1,scl_ok h.2 a⟩ ih
theorem ev_scale (z) (a : ℝ) (p : RP) : ev z (scaleR a p)=a*ev z p := by
  induction p with
  | nil => simp [scaleR,ev]
  | cons t p ih =>
    simp only [scaleR,List.map_cons,ev_cons] at ih ⊢
    rw [ih]
    ring

def ins (a : Key×I) : P → P
  | [] => [a]
  | b::bs => if a.1=b.1 then (a.1,add a.2 b.2)::bs else b::ins a bs
def insR (a : Key×ℝ) : RP → RP
  | [] => [a]
  | b::bs => if a.1=b.1 then (a.1,a.2+b.2)::bs else b::insR a bs

theorem ins_encl {a : Key×I} {b : Key×ℝ} (h : a.1=b.1 ∧ Ok a.2 b.2)
    {p : P} {q : RP} (h2 : encl p q) : encl (ins a p) (insR b q) := by
  induction h2 with
  | nil => exact List.Forall₂.cons h List.Forall₂.nil
  | @cons x y xs ys hx hrs ih =>
    by_cases he : x.1=a.1
    · have ex : a.1=x.1 := he.symm
      have ey : b.1=y.1 := h.1.symm.trans (ex.trans hx.1)
      rw [ins,insR,if_pos ex,if_pos ey]
      exact List.Forall₂.cons ⟨h.1,add_ok h.2 hx.2⟩ hrs
    · have ex : a.1≠x.1 := fun hh => he hh.symm
      have ey : b.1≠y.1 := fun hh => ex (h.1.trans (hh.trans hx.1.symm))
      rw [ins,insR,if_neg ex,if_neg ey]
      exact List.Forall₂.cons hx ih

theorem ev_ins (z) (a : Key×ℝ) (q : RP) :
    ev z (insR a q)=a.2*(z a.1.1*z a.1.2)+ev z q := by
  induction q with
  | nil => simp [insR,ev]
  | cons b q ih =>
    unfold insR
    split
    · rename_i h
      simp only [ev_cons,← h]
      ring
    · rw [ev_cons,ih,ev_cons]
      ring

def collect : P → P
  | [] => []
  | a::as => ins a (collect as)
def collectR : RP → RP
  | [] => []
  | a::as => insR a (collectR as)
theorem collect_encl {p q} (h : encl p q) : encl (collect p) (collectR q) := by
  induction h with
  | nil => exact List.Forall₂.nil
  | cons h _ ih => exact ins_encl h ih
theorem ev_collect (z) (q : RP) : ev z (collectR q)=ev z q := by
  induction q with
  | nil => rfl
  | cons a q ih => rw [collectR,ev_ins,ih,ev_cons]

def termLower (t : Key×I) : ℚ :=
  if t.1=(0,0) then t.2.lo else -max |t.2.lo| |t.2.hi|
def lower (p : P) : ℚ := (p.map termLower).sum

theorem lower_sound {p q} (h : encl p q) (z : V→ℝ) (hz0 : z 0=1)
    (hz : ∀ i, |z i|≤1) : (lower p:ℝ) ≤ ev z q := by
  induction h with
  | nil => simp [lower,ev]
  | @cons a b p q hab _ ih =>
    change (((termLower a + lower p):ℚ):ℝ) ≤ b.2*(z b.1.1*z b.1.2)+ev z q
    push_cast
    apply add_le_add _ ih
    by_cases ha : a.1=(0,0)
    · have hb : b.1=(0,0) := hab.1.symm.trans ha
      simpa [termLower,ha,hb,hz0] using hab.2.1
    · have habs : |b.2| ≤ max |(a.2.lo:ℝ)| |(a.2.hi:ℝ)| := by
        apply abs_le.mpr
        exact ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans hab.2.1),
          hab.2.2.trans ((le_abs_self _).trans (le_max_right _ _))⟩
      have hp : |z b.1.1*z b.1.2|≤1 := by
        rw [abs_mul]
        exact mul_le_one₀ (hz _) (abs_nonneg _) (hz _)
      have htotal : |b.2*(z b.1.1*z b.1.2)| ≤ max |(a.2.lo:ℝ)| |(a.2.hi:ℝ)| := by
        rw [abs_mul]
        exact (by simpa using mul_le_mul_of_nonneg_left hp (abs_nonneg b.2) : _ ≤ |b.2|).trans habs
      unfold termLower
      rw [if_neg ha]
      simp only [Rat.cast_neg,cast_max,Rat.cast_abs]
      exact (neg_le_neg htotal).trans (neg_abs_le _)

end MoserWorm.GlobalStrict.Four.LastFan


