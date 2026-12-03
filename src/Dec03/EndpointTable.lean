import Coverage.Historical.EndToEnd
import Std.Data.HashMap.Lemmas
import Std.Data.HashSet.Lemmas
open WormCoverage WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.Endpoint
abbrev Key := WormCoverage.Historical.Later.SourceId
abbrev Table := Std.HashMap Key (Option Box)

def lookup (m : Table) (k : Key) := m[k]?.join

def seedTable (bank : Array (Option Interval)) (part : Nat) (rows : List String) : Table :=
  rows.foldr (fun txt acc => match rowIn bank part txt with
    | none => acc
    | some (key,b) => acc.insert key (some b)) {}

theorem seedTable_lookup (bank : Array (Option Interval)) (part : Nat) (rows : List String) (k : Key) :
    lookup (seedTable bank part rows) k =
      rows.findSome? (fun txt => do
        let (j,b) ← rowIn bank part txt
        if j = k then some b else none) := by
  induction rows with
  | nil => simp [seedTable,lookup]
  | cons t rest ih =>
    cases rr : rowIn bank part t with
    | none => simpa [seedTable,List.findSome?_cons,rr] using ih
    | some pair =>
      obtain ⟨j,b⟩ := pair
      by_cases hk : j=k
      · subst j; simp [seedTable,lookup,List.findSome?_cons,rr]
      · simpa [seedTable,lookup,List.findSome?_cons,rr,hk,Std.HashMap.getElem?_insert] using ih

def scopedEdits (part : Nat) (es : Edits) (before : Table) : Table :=
  es.foldr (fun e m => if e.1.1 = part then m.insert e.1 e.2 else m) before

theorem scoped_eq (part : Nat) (es : Edits) (before : Table) (k : Key) (hk : k.1=part) :
    lookup (scopedEdits part es before) k = applyEdits es (lookup before) k := by
  induction es with
  | nil => simp [scopedEdits,applyEdits,editAt]
  | cons e tail ih =>
    by_cases eqk : e.1 = k
    · have same : e.1.1 = part := eqk ▸ hk
      simp [scopedEdits,applyEdits,editAt,List.find?_cons,eqk,same,hk,lookup]
    · by_cases hp : e.1.1 = part
      · simpa [scopedEdits,lookup,hp,eqk,applyEdits,editAt,List.find?_cons,Std.HashMap.getElem?_insert] using ih
      · simpa [scopedEdits,hp,eqk,applyEdits,editAt,List.find?_cons] using ih

def runStages (p : Nat) (st : List Edits) (before : Table) : Table :=
  st.foldl (fun m e => scopedEdits p e m) before

theorem stages_match (part : Nat) (st : List Edits) (m : Table) (base : Ledger) (k : Key)
    (hk : k.1=part) (same : lookup m k = base k) :
    lookup (runStages part st m) k = applyTimeline st base k := by
  induction st generalizing m base with
  | nil => exact same
  | cons e tail ih =>
    apply ih
    rw [scoped_eq part e m k hk]
    unfold applyEdits
    cases editAt e k <;> simp_all

def tableFor (part : Nat) : Table :=
  runStages part archivedFiveAreaTimeline
    (seedTable (atoms stationaryView) part (((stationaryView.shardRows[part]?).getD "").splitOn "|"))

theorem table_exact (k : Key) : lookup (tableFor k.1) k = lateResult k := by
  apply stages_match _ _ _ _ _ rfl
  exact seedTable_lookup _ _ _ _

def boxesCheck (m : Table) (boxes : List Box) : Bool :=
  let targets := Std.HashSet.ofList boxes
  m.toList.all fun e => match e.2 with
    | none => true
    | some b => targets.contains b

theorem matched (m : Table) (boxes : List Box) (valid : boxesCheck m boxes = true)
    (k : Key) (b : Box) (hit : lookup m k = some b) : b ∈ boxes := by
  have row : m[k]? = some (some b) := by
    unfold lookup at hit
    cases h : m[k]? with
    | none => simp [h] at hit
    | some box =>
      simpa [h] using congrArg some hit
  have mem := Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr row
  have good := (List.all_eq_true.mp valid) _ mem
  simpa [Std.HashSet.contains_ofList] using good

theorem box_from_part (part : Nat) (boxes : List Box) (valid : boxesCheck (tableFor part) boxes = true)
    (k : Key) (hk : k.1=part) (box : Box) (hit : lateResult k = some box) : box ∈ boxes := by
  subst part
  exact matched _ _ valid k box ((table_exact k).trans hit)
#print axioms table_exact
#print axioms box_from_part
end FifthStrict.Endpoint

