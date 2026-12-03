import Dec03.TerminalCutArea
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.TerminalCuts
open WormCoverage.Historical.Later
namespace FifthStrict.TerminalCutArea

abbrev Key := Nat × Nat × Nat × Nat

def earlier (a b : Key) : Bool :=
  if a.1 != b.1 then decide (a.1 < b.1)
  else if a.2.1 != b.2.1 then decide (a.2.1 < b.2.1)
  else if a.2.2.1 != b.2.2.1 then decide (a.2.2.1 < b.2.2.1)
  else decide (a.2.2.2 < b.2.2.2)


/-- Binary lookup on actual four-part identities. A successful lookup rechecks the key. -/
def locate (read : Nat → Option FrozenRow) (key : Key) : Nat → Nat → Nat → Option Nat
  | 0, _, _ => none
  | fuel+1, lo, hi => do
    if lo ≥ hi then none else
      let mid := (lo+hi)/2
      let row ← read mid
      if row.id == key then some mid else
        if earlier row.id key then locate read key fuel (mid+1) hi
        else locate read key fuel lo mid

def indexedLedger (read : Nat → Option FrozenRow) (count : Nat) : Ledger := fun key => do
  let index ← locate read key (Nat.log2 count+2) 0 count
  let row ← read index
  if row.id == key then some row.box else none

theorem exact_key {read : Nat → Option FrozenRow} {count : Nat} {k : Key} {b : Box}
    (h : indexedLedger read count k = some b) :
    ∃ i row, read i = some row ∧ row.id = k ∧ row.box = b := by
  unfold indexedLedger at h
  cases address : locate read k (Nat.log2 count+2) 0 count with
  | none => simp [address] at h
  | some i =>
    cases result : read i with
    | none => simp [address,result] at h
    | some row =>
      by_cases same : row.id = k
      · exact ⟨i,row,result,same,by simpa [address,result,same] using h⟩
      · simp [address,result,same] at h

def inSignedBox (c : Cut) : Prop :=
  ∃ b ∈ DirectRoute.actualPins, contained c.box b = true
theorem of_signed_box {c : Cut} (h : inSignedBox c) : Strict c := by
  obtain ⟨b,hb,hc⟩ := h
  exact fun p w placed => DirectRoute.actualPins_ok b hb p w (DirectRoute.widen hc placed)

/-- For real poses the geometry remaining to supply concerns selected cuts outside signed boxes. -/
theorem indexed_gap {read : Nat → Option FrozenRow} {count : Nat}
    (more : List Box) (more_ok : Endpoint.AllClear more) (start : Ledger)
    (chain : DirectRoute.FiniteChain (DirectRoute.actualPins++more) start (indexedLedger read count))
    (roots : ∀ (g j : Nat) (r : Row) (b : Box), Partition.partGroups[g]? = some r →
      r.cuts[j]? = some b → ¬DirectRoute.wholeBand b →
      ∃ t, DirectRoute.checkCut start (DirectRoute.actualPins++more) t b = true)
    (covered : ∀ i row, read i = some row → ∃ catalog,
      (∀ (p : Placement), Endpoint.NativeInside p row.box →
        ∃ c, selected catalog row.program c ∧ Endpoint.NativeInside p c.box) ∧
      ∀ c, selected catalog row.program c → ¬ inSignedBox c → Strict c) :
    U4 - Tight.tight ≤ mu5 - mu4 := by
  apply DirectRoute.global_gap more more_ok start (indexedLedger read count) chain _ roots
  intro k b hb p w inside
  obtain ⟨i,row,hr,_,rfl⟩ := exact_key hb
  obtain ⟨catalog,hit,budget⟩ := covered i row hr
  obtain ⟨c,sel,mem⟩ := hit p inside
  by_cases known : inSignedBox c
  · exact of_signed_box known p w mem
  · exact budget c sel known p w mem

def testRows (i : Nat) : Option FrozenRow := TerminalIntegerCutBlock0082.rows[i]?
theorem target_index : locate testRows (270,17854,12,0) 10 0 128 = some 21 := by decide +kernel
theorem target_ledger : indexedLedger testRows 128 (270,17854,12,0) = some Target270a17854p12.box := by decide +kernel
theorem reject_absent : indexedLedger testRows 128 (270,17854,12,99) = none := by decide +kernel
#print axioms indexed_gap
#print axioms target_ledger
#print axioms reject_absent
end FifthStrict.TerminalCutArea
