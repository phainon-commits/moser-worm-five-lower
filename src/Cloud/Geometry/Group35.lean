import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0560
import Cloud.Geometry.Block0561
import Cloud.Geometry.Block0562
import Cloud.Geometry.Block0563
import Cloud.Geometry.Block0564
import Cloud.Geometry.Block0565
import Cloud.Geometry.Block0566
import Cloud.Geometry.Block0567
import Cloud.Geometry.Block0568
import Cloud.Geometry.Block0569
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group35
def group : List Block := [⟨TerminalIntegerCutBlock0560.catalog,TerminalIntegerCutBlock0560.rows,TerminalIntegerCutBlock0560.checked⟩,⟨TerminalIntegerCutBlock0561.catalog,TerminalIntegerCutBlock0561.rows,TerminalIntegerCutBlock0561.checked⟩,⟨TerminalIntegerCutBlock0562.catalog,TerminalIntegerCutBlock0562.rows,TerminalIntegerCutBlock0562.checked⟩,⟨TerminalIntegerCutBlock0563.catalog,TerminalIntegerCutBlock0563.rows,TerminalIntegerCutBlock0563.checked⟩,⟨TerminalIntegerCutBlock0564.catalog,TerminalIntegerCutBlock0564.rows,TerminalIntegerCutBlock0564.checked⟩,⟨TerminalIntegerCutBlock0565.catalog,TerminalIntegerCutBlock0565.rows,TerminalIntegerCutBlock0565.checked⟩,⟨TerminalIntegerCutBlock0566.catalog,TerminalIntegerCutBlock0566.rows,TerminalIntegerCutBlock0566.checked⟩,⟨TerminalIntegerCutBlock0567.catalog,TerminalIntegerCutBlock0567.rows,TerminalIntegerCutBlock0567.checked⟩,⟨TerminalIntegerCutBlock0568.catalog,TerminalIntegerCutBlock0568.rows,TerminalIntegerCutBlock0568.checked⟩,⟨TerminalIntegerCutBlock0569.catalog,TerminalIntegerCutBlock0569.rows,TerminalIntegerCutBlock0569.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0560.catalog,TerminalIntegerCutBlock0560.rows,TerminalIntegerCutBlock0560.checked⟩) (Block0560.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0561.catalog,TerminalIntegerCutBlock0561.rows,TerminalIntegerCutBlock0561.checked⟩) (Block0561.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0562.catalog,TerminalIntegerCutBlock0562.rows,TerminalIntegerCutBlock0562.checked⟩) (Block0562.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0563.catalog,TerminalIntegerCutBlock0563.rows,TerminalIntegerCutBlock0563.checked⟩) (Block0563.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0564.catalog,TerminalIntegerCutBlock0564.rows,TerminalIntegerCutBlock0564.checked⟩) (Block0564.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0565.catalog,TerminalIntegerCutBlock0565.rows,TerminalIntegerCutBlock0565.checked⟩) (Block0565.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0566.catalog,TerminalIntegerCutBlock0566.rows,TerminalIntegerCutBlock0566.checked⟩) (Block0566.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0567.catalog,TerminalIntegerCutBlock0567.rows,TerminalIntegerCutBlock0567.checked⟩) (Block0567.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0568.catalog,TerminalIntegerCutBlock0568.rows,TerminalIntegerCutBlock0568.checked⟩) (Block0568.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0569.catalog,TerminalIntegerCutBlock0569.rows,TerminalIntegerCutBlock0569.checked⟩) (Block0569.sound h) no_blocks))))))))))
end FifthStrict.CloudGeometry.Group35
