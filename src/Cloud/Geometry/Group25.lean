import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0400
import Cloud.Geometry.Block0401
import Cloud.Geometry.Block0402
import Cloud.Geometry.Block0403
import Cloud.Geometry.Block0404
import Cloud.Geometry.Block0405
import Cloud.Geometry.Block0406
import Cloud.Geometry.Block0407
import Cloud.Geometry.Block0408
import Cloud.Geometry.Block0409
import Cloud.Geometry.Block0410
import Cloud.Geometry.Block0411
import Cloud.Geometry.Block0412
import Cloud.Geometry.Block0413
import Cloud.Geometry.Block0414
import Cloud.Geometry.Block0415
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group25
def group : List Block := [⟨TerminalIntegerCutBlock0400.catalog,TerminalIntegerCutBlock0400.rows,TerminalIntegerCutBlock0400.checked⟩,⟨TerminalIntegerCutBlock0401.catalog,TerminalIntegerCutBlock0401.rows,TerminalIntegerCutBlock0401.checked⟩,⟨TerminalIntegerCutBlock0402.catalog,TerminalIntegerCutBlock0402.rows,TerminalIntegerCutBlock0402.checked⟩,⟨TerminalIntegerCutBlock0403.catalog,TerminalIntegerCutBlock0403.rows,TerminalIntegerCutBlock0403.checked⟩,⟨TerminalIntegerCutBlock0404.catalog,TerminalIntegerCutBlock0404.rows,TerminalIntegerCutBlock0404.checked⟩,⟨TerminalIntegerCutBlock0405.catalog,TerminalIntegerCutBlock0405.rows,TerminalIntegerCutBlock0405.checked⟩,⟨TerminalIntegerCutBlock0406.catalog,TerminalIntegerCutBlock0406.rows,TerminalIntegerCutBlock0406.checked⟩,⟨TerminalIntegerCutBlock0407.catalog,TerminalIntegerCutBlock0407.rows,TerminalIntegerCutBlock0407.checked⟩,⟨TerminalIntegerCutBlock0408.catalog,TerminalIntegerCutBlock0408.rows,TerminalIntegerCutBlock0408.checked⟩,⟨TerminalIntegerCutBlock0409.catalog,TerminalIntegerCutBlock0409.rows,TerminalIntegerCutBlock0409.checked⟩,⟨TerminalIntegerCutBlock0410.catalog,TerminalIntegerCutBlock0410.rows,TerminalIntegerCutBlock0410.checked⟩,⟨TerminalIntegerCutBlock0411.catalog,TerminalIntegerCutBlock0411.rows,TerminalIntegerCutBlock0411.checked⟩,⟨TerminalIntegerCutBlock0412.catalog,TerminalIntegerCutBlock0412.rows,TerminalIntegerCutBlock0412.checked⟩,⟨TerminalIntegerCutBlock0413.catalog,TerminalIntegerCutBlock0413.rows,TerminalIntegerCutBlock0413.checked⟩,⟨TerminalIntegerCutBlock0414.catalog,TerminalIntegerCutBlock0414.rows,TerminalIntegerCutBlock0414.checked⟩,⟨TerminalIntegerCutBlock0415.catalog,TerminalIntegerCutBlock0415.rows,TerminalIntegerCutBlock0415.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0400.catalog,TerminalIntegerCutBlock0400.rows,TerminalIntegerCutBlock0400.checked⟩) (Block0400.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0401.catalog,TerminalIntegerCutBlock0401.rows,TerminalIntegerCutBlock0401.checked⟩) (Block0401.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0402.catalog,TerminalIntegerCutBlock0402.rows,TerminalIntegerCutBlock0402.checked⟩) (Block0402.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0403.catalog,TerminalIntegerCutBlock0403.rows,TerminalIntegerCutBlock0403.checked⟩) (Block0403.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0404.catalog,TerminalIntegerCutBlock0404.rows,TerminalIntegerCutBlock0404.checked⟩) (Block0404.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0405.catalog,TerminalIntegerCutBlock0405.rows,TerminalIntegerCutBlock0405.checked⟩) (Block0405.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0406.catalog,TerminalIntegerCutBlock0406.rows,TerminalIntegerCutBlock0406.checked⟩) (Block0406.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0407.catalog,TerminalIntegerCutBlock0407.rows,TerminalIntegerCutBlock0407.checked⟩) (Block0407.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0408.catalog,TerminalIntegerCutBlock0408.rows,TerminalIntegerCutBlock0408.checked⟩) (Block0408.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0409.catalog,TerminalIntegerCutBlock0409.rows,TerminalIntegerCutBlock0409.checked⟩) (Block0409.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0410.catalog,TerminalIntegerCutBlock0410.rows,TerminalIntegerCutBlock0410.checked⟩) (Block0410.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0411.catalog,TerminalIntegerCutBlock0411.rows,TerminalIntegerCutBlock0411.checked⟩) (Block0411.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0412.catalog,TerminalIntegerCutBlock0412.rows,TerminalIntegerCutBlock0412.checked⟩) (Block0412.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0413.catalog,TerminalIntegerCutBlock0413.rows,TerminalIntegerCutBlock0413.checked⟩) (Block0413.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0414.catalog,TerminalIntegerCutBlock0414.rows,TerminalIntegerCutBlock0414.checked⟩) (Block0414.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0415.catalog,TerminalIntegerCutBlock0415.rows,TerminalIntegerCutBlock0415.checked⟩) (Block0415.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group25
