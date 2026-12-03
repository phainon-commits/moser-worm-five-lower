import Dec03.EndpointTable
open WormCoverage WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.Endpoint

def applyWrites (es : Edits) (prev : Table) : Table :=
  es.foldr (fun e m => m.insert e.1 e.2) prev

def writeMap (st : List Edits) : Table :=
  st.foldl (fun m e => applyWrites e m) {}

def amended (m : Table) (prev : Ledger) (k : Key) : Option Box :=
  (m[k]?).getD (prev k)

theorem applyWrites_correct (es : Edits) (prev : Table) (base : Ledger) (k : Key) :
    amended (applyWrites es prev) base k = applyEdits es (amended prev base) k := by
  induction es with
  | nil => simp [applyWrites,applyEdits,editAt]
  | cons e rest ih =>
    by_cases same : e.1=k
    · simp [applyWrites,amended,applyEdits,editAt,same]
    · simpa [applyWrites,amended,applyEdits,editAt,same,Std.HashMap.getElem?_insert] using ih

theorem writeFold_correct (st : List Edits) (prev : Table) (base : Ledger) (k : Key) :
    amended (st.foldl (fun m e => applyWrites e m) prev) base k = applyTimeline st (amended prev base) k := by
  induction st generalizing prev with
  | nil => rfl
  | cons e rest ih =>
    change amended (rest.foldl _ (applyWrites e prev)) base k = applyTimeline rest (applyEdits e (amended prev base)) k
    rw [ih]
    have h : amended (applyWrites e prev) base = applyEdits e (amended prev base) :=
      funext (applyWrites_correct e prev base)
    rw [h]

theorem endpoint_override (k : Key) :
    lateResult k = amended (writeMap archivedFiveAreaTimeline) stationaryView.lookup k := by
  have eq := writeFold_correct archivedFiveAreaTimeline ({} : Table) stationaryView.lookup k
  have init : amended ({} : Table) stationaryView.lookup = stationaryView.lookup := by
    funext j; simp [amended]
  rw [init] at eq
  exact eq.symm

def changes := writeMap archivedFiveAreaTimeline

theorem unchanged_or_certified {boxes : List Box} (check : boxesCheck changes boxes = true)
    (k : Key) (b : Box) (hit : lateResult k = some b) :
    (changes[k]? = none ∧ stationaryView.lookup k = some b) ∨ b ∈ boxes := by
  rw [endpoint_override] at hit
  change (changes[k]?).getD (stationaryView.lookup k) = some b at hit
  cases first : changes[k]? with
  | none => exact .inl ⟨rfl,by simpa [first] using hit⟩
  | some value =>
    apply Or.inr
    apply matched changes boxes check k b
    simpa [lookup,first] using (show value = some b by simpa [first] using hit)

#print axioms endpoint_override
#print axioms unchanged_or_certified
end FifthStrict.Endpoint

