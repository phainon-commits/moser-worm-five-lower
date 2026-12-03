import Dec03.TerminalIntegerCutBlock0082
import Dec03.FinitePacketGap
import Dec03.Target270a17854p12
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.TerminalCuts
open WormCoverage.Historical.Later
namespace FifthStrict.TerminalCutArea

/-- A finite cut is useful for area only after its actual geometric box is proved strict. -/
def Strict (c : Cut) : Prop :=
  ∀ (p : Placement) (w : ℂ ≃ᵢ ℂ), Endpoint.NativeInside p c.box → U4 < normArea5 p w

theorem actual_row {catalog : Array Cut} {rows : List FrozenRow}
    (verified : validRows catalog rows = true) {row : FrozenRow} (hr : row ∈ rows)
    (geometry : ∀ c, selected catalog row.program c → Strict c)
    (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p row.box) :
    U4 < normArea5 p w := by
  obtain ⟨c,sel,mem⟩ := validRows_sound nativeReal nativeReal_mono le_trans le_total
    (nativeCoord p) 0 catalog rows verified row hr inside
  exact geometry c sel p w mem

def original270 : FrozenRow :=
  ⟨(270,17854,12,0),Target270a17854p12.box,.hit 0⟩
def cut270 : Cut := ⟨0,Target270a17854p12.box⟩

theorem actual_row_address : TerminalIntegerCutBlock0082.rows[21]? = some original270 := by rfl
theorem actual_cut_address : TerminalIntegerCutBlock0082.catalog[0]? = some cut270 := by rfl

theorem selected270 {c : Cut} (h : selected TerminalIntegerCutBlock0082.catalog original270.program c) :
    Strict c := by
  change TerminalIntegerCutBlock0082.catalog[0]? = some c at h
  rw [actual_cut_address] at h
  cases h
  exact Target270a17854p12.above

/-- The addressed frozen row goes through its actual catalog entry and its area certificate. -/
theorem frozen_target270 (p : Placement) (w : ℂ ≃ᵢ ℂ) {row : FrozenRow}
    (located : TerminalIntegerCutBlock0082.rows[21]? = some row)
    (inside : Endpoint.NativeInside p row.box) : U4 < normArea5 p w := by
  have hrow : row = original270 := Option.some.inj (located.symm.trans actual_row_address)
  subst row
  exact actual_row TerminalIntegerCutBlock0082.checked (List.mem_of_getElem? actual_row_address)
    (fun _ sel => selected270 sel) p w inside

#print axioms actual_row
#print axioms frozen_target270
end FifthStrict.TerminalCutArea
