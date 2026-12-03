import Cloud.Geometry.BankCore
import Dec03.TerminalFourNativePilot
import SelectedWAll
import Dec03.TerminalIntegerCutBlock0082
import Dec03.TerminalIntegerCutBlock0005
import Dec03.TerminalIntegerCutBlock0113
open WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
namespace FifthStrict.CloudGeometry.AuditExamples
set_option maxRecDepth 32768
set_option maxHeartbeats 0
abbrev c0 : Cut := TerminalIntegerCutBlock0082.catalog[1]'(by decide +kernel)
abbrev c1 : Cut := TerminalIntegerCutBlock0005.catalog[2]'(by decide +kernel)
abbrev c2 : Cut := TerminalIntegerCutBlock0113.catalog[415]'(by decide +kernel)
theorem three_real_entries : Sound [c0,c1,c2] :=
  cons_ok (c := c0) (FifthStrict.TerminalFourNativePilot.area1) (cons_ok (c := c1) (FifthStrict.TerminalFourNativePilot.area263) (cons_ok (c := c2) (FifthStrict.SelectedWAll.real _ (by decide +kernel)) nil_ok))
theorem misplaced_fifth_rejected : containsCut SelectedWAll.certified ⟨c2.id, c0.box⟩ = false := by decide +kernel
#print axioms three_real_entries
end FifthStrict.CloudGeometry.AuditExamples
