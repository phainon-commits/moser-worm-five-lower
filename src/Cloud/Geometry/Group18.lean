import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0288
import Cloud.Geometry.Block0289
import Cloud.Geometry.Block0290
import Cloud.Geometry.Block0291
import Cloud.Geometry.Block0292
import Cloud.Geometry.Block0293
import Cloud.Geometry.Block0294
import Cloud.Geometry.Block0295
import Cloud.Geometry.Block0296
import Cloud.Geometry.Block0297
import Cloud.Geometry.Block0298
import Cloud.Geometry.Block0299
import Cloud.Geometry.Block0300
import Cloud.Geometry.Block0301
import Cloud.Geometry.Block0302
import Cloud.Geometry.Block0303
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group18
def group : List Block := [⟨TerminalIntegerCutBlock0288.catalog,TerminalIntegerCutBlock0288.rows,TerminalIntegerCutBlock0288.checked⟩,⟨TerminalIntegerCutBlock0289.catalog,TerminalIntegerCutBlock0289.rows,TerminalIntegerCutBlock0289.checked⟩,⟨TerminalIntegerCutBlock0290.catalog,TerminalIntegerCutBlock0290.rows,TerminalIntegerCutBlock0290.checked⟩,⟨TerminalIntegerCutBlock0291.catalog,TerminalIntegerCutBlock0291.rows,TerminalIntegerCutBlock0291.checked⟩,⟨TerminalIntegerCutBlock0292.catalog,TerminalIntegerCutBlock0292.rows,TerminalIntegerCutBlock0292.checked⟩,⟨TerminalIntegerCutBlock0293.catalog,TerminalIntegerCutBlock0293.rows,TerminalIntegerCutBlock0293.checked⟩,⟨TerminalIntegerCutBlock0294.catalog,TerminalIntegerCutBlock0294.rows,TerminalIntegerCutBlock0294.checked⟩,⟨TerminalIntegerCutBlock0295.catalog,TerminalIntegerCutBlock0295.rows,TerminalIntegerCutBlock0295.checked⟩,⟨TerminalIntegerCutBlock0296.catalog,TerminalIntegerCutBlock0296.rows,TerminalIntegerCutBlock0296.checked⟩,⟨TerminalIntegerCutBlock0297.catalog,TerminalIntegerCutBlock0297.rows,TerminalIntegerCutBlock0297.checked⟩,⟨TerminalIntegerCutBlock0298.catalog,TerminalIntegerCutBlock0298.rows,TerminalIntegerCutBlock0298.checked⟩,⟨TerminalIntegerCutBlock0299.catalog,TerminalIntegerCutBlock0299.rows,TerminalIntegerCutBlock0299.checked⟩,⟨TerminalIntegerCutBlock0300.catalog,TerminalIntegerCutBlock0300.rows,TerminalIntegerCutBlock0300.checked⟩,⟨TerminalIntegerCutBlock0301.catalog,TerminalIntegerCutBlock0301.rows,TerminalIntegerCutBlock0301.checked⟩,⟨TerminalIntegerCutBlock0302.catalog,TerminalIntegerCutBlock0302.rows,TerminalIntegerCutBlock0302.checked⟩,⟨TerminalIntegerCutBlock0303.catalog,TerminalIntegerCutBlock0303.rows,TerminalIntegerCutBlock0303.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0288.catalog,TerminalIntegerCutBlock0288.rows,TerminalIntegerCutBlock0288.checked⟩) (Block0288.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0289.catalog,TerminalIntegerCutBlock0289.rows,TerminalIntegerCutBlock0289.checked⟩) (Block0289.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0290.catalog,TerminalIntegerCutBlock0290.rows,TerminalIntegerCutBlock0290.checked⟩) (Block0290.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0291.catalog,TerminalIntegerCutBlock0291.rows,TerminalIntegerCutBlock0291.checked⟩) (Block0291.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0292.catalog,TerminalIntegerCutBlock0292.rows,TerminalIntegerCutBlock0292.checked⟩) (Block0292.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0293.catalog,TerminalIntegerCutBlock0293.rows,TerminalIntegerCutBlock0293.checked⟩) (Block0293.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0294.catalog,TerminalIntegerCutBlock0294.rows,TerminalIntegerCutBlock0294.checked⟩) (Block0294.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0295.catalog,TerminalIntegerCutBlock0295.rows,TerminalIntegerCutBlock0295.checked⟩) (Block0295.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0296.catalog,TerminalIntegerCutBlock0296.rows,TerminalIntegerCutBlock0296.checked⟩) (Block0296.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0297.catalog,TerminalIntegerCutBlock0297.rows,TerminalIntegerCutBlock0297.checked⟩) (Block0297.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0298.catalog,TerminalIntegerCutBlock0298.rows,TerminalIntegerCutBlock0298.checked⟩) (Block0298.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0299.catalog,TerminalIntegerCutBlock0299.rows,TerminalIntegerCutBlock0299.checked⟩) (Block0299.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0300.catalog,TerminalIntegerCutBlock0300.rows,TerminalIntegerCutBlock0300.checked⟩) (Block0300.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0301.catalog,TerminalIntegerCutBlock0301.rows,TerminalIntegerCutBlock0301.checked⟩) (Block0301.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0302.catalog,TerminalIntegerCutBlock0302.rows,TerminalIntegerCutBlock0302.checked⟩) (Block0302.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0303.catalog,TerminalIntegerCutBlock0303.rows,TerminalIntegerCutBlock0303.checked⟩) (Block0303.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group18
