import OrderedChains
import Synchronize

open MeasureTheory Set
open scoped ENNReal BigOperators

noncomputable section
namespace MoserWorm.GlobalStrict.Four

/-- Extend a finite node sequence by repeating its terminal node. -/
def nodeAt {α : Type*} (a : α) (xs : List α) : ℕ → α
  | 0 => a
  | i+1 =>
    match xs with
    | [] => a
    | b :: bs => nodeAt b bs i

theorem Joint.last {K : Set Plane} {d : Plane} {a z : Plane × Plane}
    {xs : List (Plane × Plane)} (h : Joint K d a z xs) :
    nodeAt a xs xs.length = z := by
  induction h with
  | stop => rfl
  | next _ _ _ _ _ ih => simpa [nodeAt] using ih

theorem Joint.points {K : Set Plane} {d : Plane} {a z : Plane × Plane}
    {xs : List (Plane × Plane)} (h : Joint K d a z xs) :
    ∀ i, (nodeAt a xs i).1 ∈ K ∧ (nodeAt a xs i).2 ∈ K ∧
      abscissa d (nodeAt a xs i).1 = abscissa d (nodeAt a xs i).2 := by
  induction h with
  | stop a ha hb hx =>
    intro i
    cases i <;> exact ⟨ha,hb,hx⟩
  | next ha hb hx _ _ ih =>
    intro i
    cases i with
    | zero => exact ⟨ha,hb,hx⟩
    | succ i => exact ih i

theorem Joint.monotone_nodes {K : Set Plane} {d : Plane} {a z : Plane × Plane}
    {xs : List (Plane × Plane)} (h : Joint K d a z xs) :
    Monotone (fun i => abscissa d (nodeAt a xs i).1) := by
  induction h with
  | stop a _ _ _ =>
    apply monotone_nat_of_le_succ
    intro i
    cases i <;> exact le_rfl
  | next _ _ _ hs _ ih =>
    apply monotone_nat_of_le_succ
    intro i
    cases i with
    | zero => simpa only [Nat.zero_add, nodeAt] using hs
    | succ i => exact ih (Nat.le_succ i)

theorem turnSum_map_eq {α : Type*} (f : α → Plane) (a : α) (xs : List α) :
    turnSum (f a) (xs.map f) / 2 =
      edgeArea xs.length (fun i => f (nodeAt a xs i)) := by
  induction xs generalizing a with
  | nil => simp [turnSum, edgeArea]
  | cons b bs ih =>
    rw [List.length_cons, edgeArea, Finset.sum_range_succ']
    simp only [List.map_cons, turnSum, nodeAt]
    rw [add_div, ih, edgeArea]
    ring

/-- The signed area between arbitrary monotone paths with common endpoint vertices
is a lower bound on every convex set containing their vertices. -/
theorem monotonePaths_le_volume {d a z : Plane} (hd : d ≠ 0) (quad : QuadAreaSound)
    {K : Set Plane} (hK : Convex ℝ K) {l r : List Plane}
    (hl : Ascending K d a z l) (hr : Ascending K d a z r) :
    ENNReal.ofReal ((turnSum a l - turnSum a r)/2) ≤ volume K := by
  obtain ⟨xs,h,hp,hq⟩ := synchronize hK hl hr rfl rfl
  rw [← hp, ← hq, sub_div]
  have h1 := turnSum_map_eq Prod.fst (a,a) xs
  have h2 := turnSum_map_eq Prod.snd (a,a) xs
  change turnSum a (xs.map Prod.fst) / 2 = _ at h1
  change turnSum a (xs.map Prod.snd) / 2 = _ at h2
  rw [h1, h2]
  exact orderedChains_le_volume hd quad hK xs.length
    (fun i => (nodeAt (a,a) xs i).1) (fun i => (nodeAt (a,a) xs i).2)
    (fun i => abscissa d (nodeAt (a,a) xs i).1)
    h.monotone_nodes (by simp only [nodeAt]) (by rw [h.last])
    (fun i _ => ⟨(h.points i).1,rfl⟩)
    (fun i _ => ⟨(h.points i).2.1,(h.points i).2.2.symm⟩)

end MoserWorm.GlobalStrict.Four

#print axioms MoserWorm.GlobalStrict.Four.monotonePaths_le_volume

