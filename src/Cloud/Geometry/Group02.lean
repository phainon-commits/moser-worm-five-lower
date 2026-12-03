import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0032
import Cloud.Geometry.Block0033
import Cloud.Geometry.Block0034
import Cloud.Geometry.Block0035
import Cloud.Geometry.Block0036
import Cloud.Geometry.Block0037
import Cloud.Geometry.Block0038
import Cloud.Geometry.Block0039
import Cloud.Geometry.Block0040
import Cloud.Geometry.Block0041
import Cloud.Geometry.Block0042
import Cloud.Geometry.Block0043
import Cloud.Geometry.Block0044
import Cloud.Geometry.Block0045
import Cloud.Geometry.Block0046
import Cloud.Geometry.Block0047
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group02
def group : List Block := [⟨TerminalIntegerCutBlock0032.catalog,TerminalIntegerCutBlock0032.rows,TerminalIntegerCutBlock0032.checked⟩,⟨TerminalIntegerCutBlock0033.catalog,TerminalIntegerCutBlock0033.rows,TerminalIntegerCutBlock0033.checked⟩,⟨TerminalIntegerCutBlock0034.catalog,TerminalIntegerCutBlock0034.rows,TerminalIntegerCutBlock0034.checked⟩,⟨TerminalIntegerCutBlock0035.catalog,TerminalIntegerCutBlock0035.rows,TerminalIntegerCutBlock0035.checked⟩,⟨TerminalIntegerCutBlock0036.catalog,TerminalIntegerCutBlock0036.rows,TerminalIntegerCutBlock0036.checked⟩,⟨TerminalIntegerCutBlock0037.catalog,TerminalIntegerCutBlock0037.rows,TerminalIntegerCutBlock0037.checked⟩,⟨TerminalIntegerCutBlock0038.catalog,TerminalIntegerCutBlock0038.rows,TerminalIntegerCutBlock0038.checked⟩,⟨TerminalIntegerCutBlock0039.catalog,TerminalIntegerCutBlock0039.rows,TerminalIntegerCutBlock0039.checked⟩,⟨TerminalIntegerCutBlock0040.catalog,TerminalIntegerCutBlock0040.rows,TerminalIntegerCutBlock0040.checked⟩,⟨TerminalIntegerCutBlock0041.catalog,TerminalIntegerCutBlock0041.rows,TerminalIntegerCutBlock0041.checked⟩,⟨TerminalIntegerCutBlock0042.catalog,TerminalIntegerCutBlock0042.rows,TerminalIntegerCutBlock0042.checked⟩,⟨TerminalIntegerCutBlock0043.catalog,TerminalIntegerCutBlock0043.rows,TerminalIntegerCutBlock0043.checked⟩,⟨TerminalIntegerCutBlock0044.catalog,TerminalIntegerCutBlock0044.rows,TerminalIntegerCutBlock0044.checked⟩,⟨TerminalIntegerCutBlock0045.catalog,TerminalIntegerCutBlock0045.rows,TerminalIntegerCutBlock0045.checked⟩,⟨TerminalIntegerCutBlock0046.catalog,TerminalIntegerCutBlock0046.rows,TerminalIntegerCutBlock0046.checked⟩,⟨TerminalIntegerCutBlock0047.catalog,TerminalIntegerCutBlock0047.rows,TerminalIntegerCutBlock0047.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0032.catalog,TerminalIntegerCutBlock0032.rows,TerminalIntegerCutBlock0032.checked⟩) (Block0032.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0033.catalog,TerminalIntegerCutBlock0033.rows,TerminalIntegerCutBlock0033.checked⟩) (Block0033.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0034.catalog,TerminalIntegerCutBlock0034.rows,TerminalIntegerCutBlock0034.checked⟩) (Block0034.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0035.catalog,TerminalIntegerCutBlock0035.rows,TerminalIntegerCutBlock0035.checked⟩) (Block0035.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0036.catalog,TerminalIntegerCutBlock0036.rows,TerminalIntegerCutBlock0036.checked⟩) (Block0036.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0037.catalog,TerminalIntegerCutBlock0037.rows,TerminalIntegerCutBlock0037.checked⟩) (Block0037.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0038.catalog,TerminalIntegerCutBlock0038.rows,TerminalIntegerCutBlock0038.checked⟩) (Block0038.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0039.catalog,TerminalIntegerCutBlock0039.rows,TerminalIntegerCutBlock0039.checked⟩) (Block0039.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0040.catalog,TerminalIntegerCutBlock0040.rows,TerminalIntegerCutBlock0040.checked⟩) (Block0040.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0041.catalog,TerminalIntegerCutBlock0041.rows,TerminalIntegerCutBlock0041.checked⟩) (Block0041.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0042.catalog,TerminalIntegerCutBlock0042.rows,TerminalIntegerCutBlock0042.checked⟩) (Block0042.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0043.catalog,TerminalIntegerCutBlock0043.rows,TerminalIntegerCutBlock0043.checked⟩) (Block0043.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0044.catalog,TerminalIntegerCutBlock0044.rows,TerminalIntegerCutBlock0044.checked⟩) (Block0044.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0045.catalog,TerminalIntegerCutBlock0045.rows,TerminalIntegerCutBlock0045.checked⟩) (Block0045.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0046.catalog,TerminalIntegerCutBlock0046.rows,TerminalIntegerCutBlock0046.checked⟩) (Block0046.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0047.catalog,TerminalIntegerCutBlock0047.rows,TerminalIntegerCutBlock0047.checked⟩) (Block0047.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group02
