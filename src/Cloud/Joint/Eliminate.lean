import Cloud.Joint.Translate
open MoserWorm MeasureTheory Set
open scoped ENNReal
namespace FifthStrict.CloudJoint

def mulF (n : Nat) (f : Form) : Form := (n*f.1,n*f.2.1,n*f.2.2)
theorem val_mulF (n : Nat) (f : Form) (x y : ℝ) :
    val (mulF n f) x y = n * val f x y := by
  simp [mulF,val]; ring

theorem val_neg (f : Form) (x y : ℝ) : val (-f) x y = -val f x y := by
  rcases f with ⟨a,b,c⟩; simp [val]; ring

theorem val_sub (a b : Form) (x y : ℝ) :
    val (a-b) x y = val a x y - val b x y := by
  rw [sub_eq_add_neg,val_add,val_neg]; ring

structure Dual where
  den : Nat
  terms : List (Form × Nat)

def mixture (ts : List (Form × Nat)) : Form :=
  (ts.map fun w => mulF w.2 w.1).sum

def Feasible (ctx : List Form) (x y : ℝ) : Prop := ∀ f ∈ ctx, 0 ≤ val f x y

theorem feasible_cons {ctx f x y} (h : Feasible ctx x y) (ok : 0 ≤ val f x y) :
    Feasible (f::ctx) x y := by
  intro g hg; rcases List.mem_cons.mp hg with rfl | hm
  · exact ok
  · exact h _ hm

def dualOK (ctx : List Form) (f : Form) (d : Dual) : Bool :=
  let r := mulF d.den f - mixture d.terms
  decide (0 < d.den ∧ r.1 = 0 ∧ r.2.1 = 0 ∧ 0 < r.2.2) &&
    d.terms.all (fun w => decide (w.1 ∈ ctx))

theorem mixture_nonneg {ctx x y} (h : Feasible ctx x y) (ts : List (Form × Nat))
    (ok : ∀ w ∈ ts, w.1 ∈ ctx) : 0 ≤ val (mixture ts) x y := by
  induction ts with
  | nil => simp [mixture,val]
  | cons w tl ih =>
    have mem := ok w (by simp)
    have tail := ih (fun z hz => ok z (by simp [hz]))
    change 0 ≤ val (mulF w.2 w.1 + mixture tl) x y
    rw [val_add,val_mulF]
    exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) (h _ mem)) tail

theorem dual_sound {ctx f d x y} (ok : dualOK ctx f d = true) (h : Feasible ctx x y) :
    0 < val f x y := by
  obtain ⟨num,allowed⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hn,hx,hy,hc⟩ := of_decide_eq_true num
  let r := mulF d.den f - mixture d.terms
  have hr : 0 < val r x y := by
    change r.1 = 0 at hx
    change r.2.1 = 0 at hy
    change 0 < r.2.2 at hc
    simpa [val,hx,hy] using (show (0:ℝ) < r.2.2 by exact_mod_cast hc)
  have hm := mixture_nonneg h d.terms (fun w hw => of_decide_eq_true ((List.all_eq_true.mp allowed) w hw))
  change 0 < val (mulF d.den f - mixture d.terms) x y at hr
  rw [val_sub,val_mulF] at hr
  exact pos_of_mul_pos_right (lt_of_le_of_lt hm (sub_pos.mp hr)) (Nat.cast_nonneg _)

def certsOK (ctx : List Form) : List Form → List Dual → Bool
  | [], [] => true
  | f::fs, d::ds => dualOK ctx f d && certsOK ctx fs ds
  | _, _ => false

theorem certs_sound {ctx x y} (h : Feasible ctx x y) (fs : List Form) (ds : List Dual)
    (ok : certsOK ctx fs ds = true) : ∀ f ∈ fs, 0 < val f x y := by
  induction fs generalizing ds with
  | nil => simp
  | cons a tl ih =>
    cases ds with
    | nil => simp [certsOK] at ok
    | cons d ds =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp ok
      intro f hf
      rcases List.mem_cons.mp hf with rfl | htl
      · exact dual_sound head h
      · exact ih ds tail f htl

inductive Program where
  | infeasible (d : Dual)
  | split (f : Form) (l r : Program)
  | fan (l : List V) (positivity : List Dual) (next : Program)

def verify (pool : List V) (ctx : List Form) : Program → Bool
  | .infeasible d => dualOK ctx (0,0,0) d
  | .split f l r => verify pool (f::ctx) l && verify pool ((-f)::ctx) r
  | .fan l ds next =>
    decide (3 ≤ l.length) && l.all (fun v => decide (v ∈ pool)) &&
    certsOK ctx (spokes l) ds && verify pool (cap (areaL l)::ctx) next

theorem verify_sound {pool : List V} {x y : ℝ} {K : Set ℂ} (conv : Convex ℝ K)
    (upper : volume K ≤ ENNReal.ofReal IntegerCaps.gridBudget)
    (placed : ∀ v ∈ pool, pos v x y ∈ K) (p : Program) (ctx : List Form)
    (ok : verify pool ctx p = true) (feasible : Feasible ctx x y) : False := by
  induction p generalizing ctx with
  | infeasible d =>
    have zero := dual_sound ok feasible
    simpa [val] using zero
  | split f l r hl hr =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    rcases le_total 0 (val f x y) with pos | neg
    · exact hl _ left (feasible_cons feasible pos)
    · exact hr _ right (feasible_cons feasible (by rw [val_neg]; linarith))
  | fan l ds next ih =>
    obtain ⟨prev,k⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨first,cs⟩ := Bool.and_eq_true_iff.mp prev
    obtain ⟨len,vs⟩ := Bool.and_eq_true_iff.mp first
    apply ih _ k (feasible_cons feasible ?_)
    exact area_cap conv upper (fun v hv => placed _ (of_decide_eq_true ((List.all_eq_true.mp vs) v hv)))
      (of_decide_eq_true len) (certs_sound feasible _ _ cs)

open IntegerCaps

def wallForm (w : Wall) (p : Pt) : Form :=
  (-w.nx,-w.ny,w.bound-w.nx*p.1-w.ny*p.2)

def initialOK (d : CutData) (moving : List Pt) (ws : List (Wall × Pt)) : Bool :=
  ws.all (fun z => decide (z.1 ∈ coreWalls d.core ∧ z.2 ∈ moving))

theorem initial_sound {d moving ws x y} {K : Set ℂ} (conv : Convex ℝ K)
    (upper : volume K ≤ ENNReal.ofReal gridBudget) (hc : provesCore d = true)
    (fixed : ∀ p ∈ d.core.toList, planeG p ∈ K)
    (moved : ∀ p ∈ moving, pos (true,p) x y ∈ K)
    (hw : initialOK d moving ws = true) :
    Feasible (ws.map (fun z => wallForm z.1 z.2)) x y := by
  obtain ⟨listEq,valid⟩ := Bool.and_eq_true_iff.mp hc
  intro f hf
  obtain ⟨⟨w,q⟩,hz,rfl⟩ := List.mem_map.mp hf
  obtain ⟨hm,mq⟩ := of_decide_eq_true ((List.all_eq_true.mp hw) _ hz)
  change w ∈ coreWalls d.core at hm
  rw [←of_decide_eq_true listEq] at hm
  obtain ⟨v,hv,he⟩ := List.mem_map.mp hm
  have bound := wall_sound ((List.all_eq_true.mp valid) v hv) conv fixed upper _ (moved q mq)
  rw [he] at bound
  simp [Holds,pos] at bound
  simp [wallForm,val]
  linarith

#print axioms verify_sound
end FifthStrict.CloudJoint
