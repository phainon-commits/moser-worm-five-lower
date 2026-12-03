import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0480
import Cloud.Geometry.Block0481
import Cloud.Geometry.Block0482
import Cloud.Geometry.Block0483
import Cloud.Geometry.Block0484
import Cloud.Geometry.Block0485
import Cloud.Geometry.Block0486
import Cloud.Geometry.Block0487
import Cloud.Geometry.Block0488
import Cloud.Geometry.Block0489
import Cloud.Geometry.Block0490
import Cloud.Geometry.Block0491
import Cloud.Geometry.Block0492
import Cloud.Geometry.Block0493
import Cloud.Geometry.Block0494
import Cloud.Geometry.Block0495
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group30
def group : List Block := [⟨TerminalIntegerCutBlock0480.catalog,TerminalIntegerCutBlock0480.rows,TerminalIntegerCutBlock0480.checked⟩,⟨TerminalIntegerCutBlock0481.catalog,TerminalIntegerCutBlock0481.rows,TerminalIntegerCutBlock0481.checked⟩,⟨TerminalIntegerCutBlock0482.catalog,TerminalIntegerCutBlock0482.rows,TerminalIntegerCutBlock0482.checked⟩,⟨TerminalIntegerCutBlock0483.catalog,TerminalIntegerCutBlock0483.rows,TerminalIntegerCutBlock0483.checked⟩,⟨TerminalIntegerCutBlock0484.catalog,TerminalIntegerCutBlock0484.rows,TerminalIntegerCutBlock0484.checked⟩,⟨TerminalIntegerCutBlock0485.catalog,TerminalIntegerCutBlock0485.rows,TerminalIntegerCutBlock0485.checked⟩,⟨TerminalIntegerCutBlock0486.catalog,TerminalIntegerCutBlock0486.rows,TerminalIntegerCutBlock0486.checked⟩,⟨TerminalIntegerCutBlock0487.catalog,TerminalIntegerCutBlock0487.rows,TerminalIntegerCutBlock0487.checked⟩,⟨TerminalIntegerCutBlock0488.catalog,TerminalIntegerCutBlock0488.rows,TerminalIntegerCutBlock0488.checked⟩,⟨TerminalIntegerCutBlock0489.catalog,TerminalIntegerCutBlock0489.rows,TerminalIntegerCutBlock0489.checked⟩,⟨TerminalIntegerCutBlock0490.catalog,TerminalIntegerCutBlock0490.rows,TerminalIntegerCutBlock0490.checked⟩,⟨TerminalIntegerCutBlock0491.catalog,TerminalIntegerCutBlock0491.rows,TerminalIntegerCutBlock0491.checked⟩,⟨TerminalIntegerCutBlock0492.catalog,TerminalIntegerCutBlock0492.rows,TerminalIntegerCutBlock0492.checked⟩,⟨TerminalIntegerCutBlock0493.catalog,TerminalIntegerCutBlock0493.rows,TerminalIntegerCutBlock0493.checked⟩,⟨TerminalIntegerCutBlock0494.catalog,TerminalIntegerCutBlock0494.rows,TerminalIntegerCutBlock0494.checked⟩,⟨TerminalIntegerCutBlock0495.catalog,TerminalIntegerCutBlock0495.rows,TerminalIntegerCutBlock0495.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0480.catalog,TerminalIntegerCutBlock0480.rows,TerminalIntegerCutBlock0480.checked⟩) (Block0480.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0481.catalog,TerminalIntegerCutBlock0481.rows,TerminalIntegerCutBlock0481.checked⟩) (Block0481.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0482.catalog,TerminalIntegerCutBlock0482.rows,TerminalIntegerCutBlock0482.checked⟩) (Block0482.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0483.catalog,TerminalIntegerCutBlock0483.rows,TerminalIntegerCutBlock0483.checked⟩) (Block0483.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0484.catalog,TerminalIntegerCutBlock0484.rows,TerminalIntegerCutBlock0484.checked⟩) (Block0484.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0485.catalog,TerminalIntegerCutBlock0485.rows,TerminalIntegerCutBlock0485.checked⟩) (Block0485.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0486.catalog,TerminalIntegerCutBlock0486.rows,TerminalIntegerCutBlock0486.checked⟩) (Block0486.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0487.catalog,TerminalIntegerCutBlock0487.rows,TerminalIntegerCutBlock0487.checked⟩) (Block0487.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0488.catalog,TerminalIntegerCutBlock0488.rows,TerminalIntegerCutBlock0488.checked⟩) (Block0488.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0489.catalog,TerminalIntegerCutBlock0489.rows,TerminalIntegerCutBlock0489.checked⟩) (Block0489.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0490.catalog,TerminalIntegerCutBlock0490.rows,TerminalIntegerCutBlock0490.checked⟩) (Block0490.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0491.catalog,TerminalIntegerCutBlock0491.rows,TerminalIntegerCutBlock0491.checked⟩) (Block0491.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0492.catalog,TerminalIntegerCutBlock0492.rows,TerminalIntegerCutBlock0492.checked⟩) (Block0492.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0493.catalog,TerminalIntegerCutBlock0493.rows,TerminalIntegerCutBlock0493.checked⟩) (Block0493.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0494.catalog,TerminalIntegerCutBlock0494.rows,TerminalIntegerCutBlock0494.checked⟩) (Block0494.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0495.catalog,TerminalIntegerCutBlock0495.rows,TerminalIntegerCutBlock0495.checked⟩) (Block0495.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group30
