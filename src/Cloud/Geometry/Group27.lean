import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0432
import Cloud.Geometry.Block0433
import Cloud.Geometry.Block0434
import Cloud.Geometry.Block0435
import Cloud.Geometry.Block0436
import Cloud.Geometry.Block0437
import Cloud.Geometry.Block0438
import Cloud.Geometry.Block0439
import Cloud.Geometry.Block0440
import Cloud.Geometry.Block0441
import Cloud.Geometry.Block0442
import Cloud.Geometry.Block0443
import Cloud.Geometry.Block0444
import Cloud.Geometry.Block0445
import Cloud.Geometry.Block0446
import Cloud.Geometry.Block0447
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group27
def group : List Block := [⟨TerminalIntegerCutBlock0432.catalog,TerminalIntegerCutBlock0432.rows,TerminalIntegerCutBlock0432.checked⟩,⟨TerminalIntegerCutBlock0433.catalog,TerminalIntegerCutBlock0433.rows,TerminalIntegerCutBlock0433.checked⟩,⟨TerminalIntegerCutBlock0434.catalog,TerminalIntegerCutBlock0434.rows,TerminalIntegerCutBlock0434.checked⟩,⟨TerminalIntegerCutBlock0435.catalog,TerminalIntegerCutBlock0435.rows,TerminalIntegerCutBlock0435.checked⟩,⟨TerminalIntegerCutBlock0436.catalog,TerminalIntegerCutBlock0436.rows,TerminalIntegerCutBlock0436.checked⟩,⟨TerminalIntegerCutBlock0437.catalog,TerminalIntegerCutBlock0437.rows,TerminalIntegerCutBlock0437.checked⟩,⟨TerminalIntegerCutBlock0438.catalog,TerminalIntegerCutBlock0438.rows,TerminalIntegerCutBlock0438.checked⟩,⟨TerminalIntegerCutBlock0439.catalog,TerminalIntegerCutBlock0439.rows,TerminalIntegerCutBlock0439.checked⟩,⟨TerminalIntegerCutBlock0440.catalog,TerminalIntegerCutBlock0440.rows,TerminalIntegerCutBlock0440.checked⟩,⟨TerminalIntegerCutBlock0441.catalog,TerminalIntegerCutBlock0441.rows,TerminalIntegerCutBlock0441.checked⟩,⟨TerminalIntegerCutBlock0442.catalog,TerminalIntegerCutBlock0442.rows,TerminalIntegerCutBlock0442.checked⟩,⟨TerminalIntegerCutBlock0443.catalog,TerminalIntegerCutBlock0443.rows,TerminalIntegerCutBlock0443.checked⟩,⟨TerminalIntegerCutBlock0444.catalog,TerminalIntegerCutBlock0444.rows,TerminalIntegerCutBlock0444.checked⟩,⟨TerminalIntegerCutBlock0445.catalog,TerminalIntegerCutBlock0445.rows,TerminalIntegerCutBlock0445.checked⟩,⟨TerminalIntegerCutBlock0446.catalog,TerminalIntegerCutBlock0446.rows,TerminalIntegerCutBlock0446.checked⟩,⟨TerminalIntegerCutBlock0447.catalog,TerminalIntegerCutBlock0447.rows,TerminalIntegerCutBlock0447.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0432.catalog,TerminalIntegerCutBlock0432.rows,TerminalIntegerCutBlock0432.checked⟩) (Block0432.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0433.catalog,TerminalIntegerCutBlock0433.rows,TerminalIntegerCutBlock0433.checked⟩) (Block0433.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0434.catalog,TerminalIntegerCutBlock0434.rows,TerminalIntegerCutBlock0434.checked⟩) (Block0434.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0435.catalog,TerminalIntegerCutBlock0435.rows,TerminalIntegerCutBlock0435.checked⟩) (Block0435.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0436.catalog,TerminalIntegerCutBlock0436.rows,TerminalIntegerCutBlock0436.checked⟩) (Block0436.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0437.catalog,TerminalIntegerCutBlock0437.rows,TerminalIntegerCutBlock0437.checked⟩) (Block0437.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0438.catalog,TerminalIntegerCutBlock0438.rows,TerminalIntegerCutBlock0438.checked⟩) (Block0438.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0439.catalog,TerminalIntegerCutBlock0439.rows,TerminalIntegerCutBlock0439.checked⟩) (Block0439.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0440.catalog,TerminalIntegerCutBlock0440.rows,TerminalIntegerCutBlock0440.checked⟩) (Block0440.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0441.catalog,TerminalIntegerCutBlock0441.rows,TerminalIntegerCutBlock0441.checked⟩) (Block0441.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0442.catalog,TerminalIntegerCutBlock0442.rows,TerminalIntegerCutBlock0442.checked⟩) (Block0442.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0443.catalog,TerminalIntegerCutBlock0443.rows,TerminalIntegerCutBlock0443.checked⟩) (Block0443.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0444.catalog,TerminalIntegerCutBlock0444.rows,TerminalIntegerCutBlock0444.checked⟩) (Block0444.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0445.catalog,TerminalIntegerCutBlock0445.rows,TerminalIntegerCutBlock0445.checked⟩) (Block0445.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0446.catalog,TerminalIntegerCutBlock0446.rows,TerminalIntegerCutBlock0446.checked⟩) (Block0446.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0447.catalog,TerminalIntegerCutBlock0447.rows,TerminalIntegerCutBlock0447.checked⟩) (Block0447.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group27
