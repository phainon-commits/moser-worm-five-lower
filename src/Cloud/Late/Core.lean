import Cloud.Middle.SnapshotCoverage
import Dec03.SemanticRoute
import Coverage.Historical.Snapshots.stationaryView
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0

abbrev Reaches := SemanticRoute.Enters frozen

abbrev decode (part : Nat) : List (WormCoverage.Historical.Later.SourceId × Box) :=
  CloudMiddle.decodedPart stationaryView part

theorem decoded {k : WormCoverage.Historical.Later.SourceId} {b : Box} (h : stationaryView.lookup k = some b) :
    (k,b) ∈ decode k.1 := CloudMiddle.source_mem h

theorem part_bound {k : WormCoverage.Historical.Later.SourceId} {b : Box} (h : stationaryView.lookup k = some b) :
    k.1 < 1024 := by
  have complete : stationaryView.shardRows.size = 1024 := by decide +kernel
  simpa only [complete] using CloudMiddle.part_lt h

def Good (xs : List (WormCoverage.Historical.Later.SourceId × Box)) : Prop :=
  ∀ row ∈ xs, Reaches row.2

theorem goodNil : Good [] := by simp [Good]
theorem goodCons (row : WormCoverage.Historical.Later.SourceId × Box) (rows : List (WormCoverage.Historical.Later.SourceId × Box))
    (h : Reaches row.2) (tail : Good rows) : Good (row :: rows) := by
  intro a found
  rcases List.mem_cons.mp found with eq | next
  · subst a
    exact h
  · exact tail a next

theorem goodAppend {xs ys : List (WormCoverage.Historical.Later.SourceId × Box)} (a : Good xs) (b : Good ys) :
    Good (xs ++ ys) := by
  intro row h
  rcases List.mem_append.mp h with l | r
  · exact a row l
  · exact b row r

theorem land (a b : Box) (k : WormCoverage.Historical.Later.SourceId) (target : frozen k = some b)
    (includes : contained a b = true) : Reaches a := by
  intro p w inside
  exact .inr ⟨k,b,target,DirectRoute.widen includes inside⟩

theorem geometry (r : FullHigh.Rule) (b : Box) (ok : EfficientHigh.check r b = true) :
    Reaches b :=
  SemanticRoute.closed_root (fun _ _ hit => FullHigh.rule_strict _ _ _ _
    ((EfficientHigh.check_eq r b).symm.trans ok) hit)

theorem fork (a b c : Box) (axis : Nat) (m : Int) (s : split a axis m = some (b,c))
    (l : Reaches b) (r : Reaches c) : Reaches a := by
  intro p w inside
  exact (split_sound nativeReal (nativeCoord p) le_total 0 a axis m b c s inside).elim
    (l p w) (r p w)

inductive LatePlan where
  | land (b : Box) (k : WormCoverage.Historical.Later.SourceId)
  | geometry (r : FullHigh.Rule)
  | fork (axis : Nat) (m : Int) (l r : LatePlan)

def LatePlan.check : LatePlan → Box → Bool
  | .land b k, a => decide (frozen k = some b) && contained a b
  | .geometry r, b => EfficientHigh.check r b
  | .fork axis m l r, a =>
    match split a axis m with
    | none => false
    | some (b, c) => l.check b && r.check c

theorem LatePlan.sound (p : LatePlan) (a : Box) (ok : p.check a = true) : Reaches a := by
  induction p generalizing a with
  | land b k =>
    obtain ⟨ht, hi⟩ := Bool.and_eq_true_iff.mp ok
    exact CloudLate.land a b k (of_decide_eq_true ht) hi
  | geometry r =>
    exact CloudLate.geometry r a ok
  | fork axis m l r il ir =>
    unfold LatePlan.check at ok
    cases hs : split a axis m with
    | none => simp [hs] at ok
    | some bc =>
      obtain ⟨b, c⟩ := bc
      simp [hs] at ok
      obtain ⟨hl, hr⟩ := ok
      exact CloudLate.fork a b c axis m hs (il b hl) (ir c hr)

def checkLateBatch (rows : List (LatePlan × Box)) : Bool :=
  rows.all fun r => r.1.check r.2

theorem reaches_of_batch {rows : List (LatePlan × Box)}
    (ok : checkLateBatch rows = true) (i : Nat) {p : LatePlan} {a : Box}
    (hi : rows[i]? = some (p, a)) : Reaches a :=
  p.sound a ((List.all_eq_true.mp ok) (p, a) (List.mem_of_getElem? hi))

inductive LatePlanH where
  | hole (idx : Nat)
  | land (b : Box) (k : WormCoverage.Historical.Later.SourceId)
  | geometry (r : FullHigh.Rule)
  | fork (axis : Nat) (m : Int) (l r : LatePlanH)

def LatePlanH.check (holes : List Box) : LatePlanH → Box → Bool
  | .hole idx, a => decide (holes[idx]? = some a)
  | .land b k, a => decide (frozen k = some b) && contained a b
  | .geometry r, b => EfficientHigh.check r b
  | .fork axis m l r, a =>
    match split a axis m with
    | none => false
    | some (b, c) => l.check holes b && r.check holes c

theorem LatePlanH.sound {holes : List Box} (hh : ∀ b ∈ holes, Reaches b)
    (p : LatePlanH) (a : Box) (ok : p.check holes a = true) : Reaches a := by
  induction p generalizing a with
  | hole idx => exact hh a (List.mem_of_getElem? (of_decide_eq_true ok))
  | land b k =>
    obtain ⟨ht, hi⟩ := Bool.and_eq_true_iff.mp ok
    exact CloudLate.land a b k (of_decide_eq_true ht) hi
  | geometry r => exact CloudLate.geometry r a ok
  | fork axis m l r il ir =>
    unfold LatePlanH.check at ok
    cases hs : split a axis m with
    | none => simp [hs] at ok
    | some bc =>
      obtain ⟨b, c⟩ := bc
      simp [hs] at ok
      obtain ⟨hl, hr⟩ := ok
      exact CloudLate.fork a b c axis m hs (il b hl) (ir c hr)

theorem holesNil : ∀ b ∈ ([] : List Box), Reaches b := fun _ h => nomatch h
theorem holesCons {b : Box} {bs : List Box} (hb : Reaches b) (hbs : ∀ x ∈ bs, Reaches x) :
    ∀ x ∈ b :: bs, Reaches x := fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ hb) (hbs _)
end FifthStrict.CloudLate
