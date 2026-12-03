import Dec03.AddressedCutLedger
import Dec03.TerminalIntegerCutRegistry

open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.TerminalCuts
open WormCoverage.Historical.Later
namespace FifthStrict.TerminalCutArea
namespace Registry
abbrev Bank := WormCoverage.TerminalIntegerCutRegistry.Block
abbrev blocks := WormCoverage.TerminalIntegerCutRegistry.blocks

def read (i : Nat) := WormCoverage.TerminalIntegerCutRegistry.frozenRowAt (i/128) (i%128)
def frozen : Ledger := indexedLedger read 72936

/-- The terminal geometry obligations refer to the real, registered rows and selected cuts. -/
def RemainingGeometry : Prop :=
  ∀ (bi ri : Nat) (block : Bank) (row : FrozenRow) (c : Cut),
    blocks[bi]? = some block → block.rows[ri]? = some row →
    selected block.catalog row.program c → ¬ inSignedBox c → Strict c

theorem remaining_of_cut_bound
    (h : ∀ (bi : Nat) (block : Bank) (i : Nat) (c : Cut), blocks[bi]? = some block →
      block.catalog[i]? = some c → ¬inSignedBox c → Strict c) : RemainingGeometry := by
  intro bi ri block row c hb _ selectedC
  obtain ⟨i,hi⟩ := picks selectedC
  exact h bi block i c hb hi

theorem from_registry (more : List Box) (signed : Endpoint.AllClear more) (start : Ledger)
    (chain : DirectRoute.FiniteChain (DirectRoute.actualPins++more) start frozen)
    (roots : ∀ (g j : Nat) (r : Row) (b : Box), Partition.partGroups[g]? = some r →
      r.cuts[j]? = some b → ¬DirectRoute.wholeBand b →
      ∃ t, DirectRoute.checkCut start (DirectRoute.actualPins++more) t b = true)
    (geom : RemainingGeometry) : U4-Tight.tight ≤ mu5-mu4 := by
  apply indexed_gap (read := read) (count := 72936) more signed start chain roots
  intro i row hr
  change (blocks[i/128]?.bind fun b => b.rows[i%128]?) = some row at hr
  cases hb : blocks[i/128]? with
  | none => simp [hb] at hr
  | some block =>
    have hrow : block.rows[i%128]? = some row := by simpa [hb] using hr
    refine ⟨block.catalog, ?_, fun c sel => geom _ _ _ _ c hb hrow sel⟩
    intro p mem
    exact WormCoverage.TerminalIntegerCutRegistry.covered nativeReal nativeReal_mono le_trans le_total
      (nativeCoord p) 0 block row (List.mem_of_getElem? hrow) mem

set_option maxRecDepth 131072
set_option maxHeartbeats 0
theorem frozen_lookup_target : frozen (270,17854,12,0) = some Target270a17854p12.box := by decide +kernel
theorem target_from_registered_id (p : Placement) (w : ℂ ≃ᵢ ℂ) {b : Box}
    (h : frozen (270,17854,12,0) = some b) (hit : Endpoint.NativeInside p b) :
    U4 < normArea5 p w := by
  have hb : b = Target270a17854p12.box := Option.some.inj (h.symm.trans frozen_lookup_target)
  exact Target270a17854p12.above p w (hb ▸ hit)
#print axioms from_registry
#print axioms target_from_registered_id
end Registry
end FifthStrict.TerminalCutArea
