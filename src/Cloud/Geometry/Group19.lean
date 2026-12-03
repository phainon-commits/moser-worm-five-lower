import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0304
import Cloud.Geometry.Block0305
import Cloud.Geometry.Block0306
import Cloud.Geometry.Block0307
import Cloud.Geometry.Block0308
import Cloud.Geometry.Block0309
import Cloud.Geometry.Block0310
import Cloud.Geometry.Block0311
import Cloud.Geometry.Block0312
import Cloud.Geometry.Block0313
import Cloud.Geometry.Block0314
import Cloud.Geometry.Block0315
import Cloud.Geometry.Block0316
import Cloud.Geometry.Block0317
import Cloud.Geometry.Block0318
import Cloud.Geometry.Block0319
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group19
def group : List Block := [⟨TerminalIntegerCutBlock0304.catalog,TerminalIntegerCutBlock0304.rows,TerminalIntegerCutBlock0304.checked⟩,⟨TerminalIntegerCutBlock0305.catalog,TerminalIntegerCutBlock0305.rows,TerminalIntegerCutBlock0305.checked⟩,⟨TerminalIntegerCutBlock0306.catalog,TerminalIntegerCutBlock0306.rows,TerminalIntegerCutBlock0306.checked⟩,⟨TerminalIntegerCutBlock0307.catalog,TerminalIntegerCutBlock0307.rows,TerminalIntegerCutBlock0307.checked⟩,⟨TerminalIntegerCutBlock0308.catalog,TerminalIntegerCutBlock0308.rows,TerminalIntegerCutBlock0308.checked⟩,⟨TerminalIntegerCutBlock0309.catalog,TerminalIntegerCutBlock0309.rows,TerminalIntegerCutBlock0309.checked⟩,⟨TerminalIntegerCutBlock0310.catalog,TerminalIntegerCutBlock0310.rows,TerminalIntegerCutBlock0310.checked⟩,⟨TerminalIntegerCutBlock0311.catalog,TerminalIntegerCutBlock0311.rows,TerminalIntegerCutBlock0311.checked⟩,⟨TerminalIntegerCutBlock0312.catalog,TerminalIntegerCutBlock0312.rows,TerminalIntegerCutBlock0312.checked⟩,⟨TerminalIntegerCutBlock0313.catalog,TerminalIntegerCutBlock0313.rows,TerminalIntegerCutBlock0313.checked⟩,⟨TerminalIntegerCutBlock0314.catalog,TerminalIntegerCutBlock0314.rows,TerminalIntegerCutBlock0314.checked⟩,⟨TerminalIntegerCutBlock0315.catalog,TerminalIntegerCutBlock0315.rows,TerminalIntegerCutBlock0315.checked⟩,⟨TerminalIntegerCutBlock0316.catalog,TerminalIntegerCutBlock0316.rows,TerminalIntegerCutBlock0316.checked⟩,⟨TerminalIntegerCutBlock0317.catalog,TerminalIntegerCutBlock0317.rows,TerminalIntegerCutBlock0317.checked⟩,⟨TerminalIntegerCutBlock0318.catalog,TerminalIntegerCutBlock0318.rows,TerminalIntegerCutBlock0318.checked⟩,⟨TerminalIntegerCutBlock0319.catalog,TerminalIntegerCutBlock0319.rows,TerminalIntegerCutBlock0319.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0304.catalog,TerminalIntegerCutBlock0304.rows,TerminalIntegerCutBlock0304.checked⟩) (Block0304.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0305.catalog,TerminalIntegerCutBlock0305.rows,TerminalIntegerCutBlock0305.checked⟩) (Block0305.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0306.catalog,TerminalIntegerCutBlock0306.rows,TerminalIntegerCutBlock0306.checked⟩) (Block0306.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0307.catalog,TerminalIntegerCutBlock0307.rows,TerminalIntegerCutBlock0307.checked⟩) (Block0307.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0308.catalog,TerminalIntegerCutBlock0308.rows,TerminalIntegerCutBlock0308.checked⟩) (Block0308.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0309.catalog,TerminalIntegerCutBlock0309.rows,TerminalIntegerCutBlock0309.checked⟩) (Block0309.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0310.catalog,TerminalIntegerCutBlock0310.rows,TerminalIntegerCutBlock0310.checked⟩) (Block0310.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0311.catalog,TerminalIntegerCutBlock0311.rows,TerminalIntegerCutBlock0311.checked⟩) (Block0311.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0312.catalog,TerminalIntegerCutBlock0312.rows,TerminalIntegerCutBlock0312.checked⟩) (Block0312.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0313.catalog,TerminalIntegerCutBlock0313.rows,TerminalIntegerCutBlock0313.checked⟩) (Block0313.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0314.catalog,TerminalIntegerCutBlock0314.rows,TerminalIntegerCutBlock0314.checked⟩) (Block0314.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0315.catalog,TerminalIntegerCutBlock0315.rows,TerminalIntegerCutBlock0315.checked⟩) (Block0315.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0316.catalog,TerminalIntegerCutBlock0316.rows,TerminalIntegerCutBlock0316.checked⟩) (Block0316.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0317.catalog,TerminalIntegerCutBlock0317.rows,TerminalIntegerCutBlock0317.checked⟩) (Block0317.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0318.catalog,TerminalIntegerCutBlock0318.rows,TerminalIntegerCutBlock0318.checked⟩) (Block0318.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0319.catalog,TerminalIntegerCutBlock0319.rows,TerminalIntegerCutBlock0319.checked⟩) (Block0319.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group19
