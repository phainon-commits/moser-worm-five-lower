import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0384
import Cloud.Geometry.Block0385
import Cloud.Geometry.Block0386
import Cloud.Geometry.Block0387
import Cloud.Geometry.Block0388
import Cloud.Geometry.Block0389
import Cloud.Geometry.Block0390
import Cloud.Geometry.Block0391
import Cloud.Geometry.Block0392
import Cloud.Geometry.Block0393
import Cloud.Geometry.Block0394
import Cloud.Geometry.Block0395
import Cloud.Geometry.Block0396
import Cloud.Geometry.Block0397
import Cloud.Geometry.Block0398
import Cloud.Geometry.Block0399
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group24
def group : List Block := [⟨TerminalIntegerCutBlock0384.catalog,TerminalIntegerCutBlock0384.rows,TerminalIntegerCutBlock0384.checked⟩,⟨TerminalIntegerCutBlock0385.catalog,TerminalIntegerCutBlock0385.rows,TerminalIntegerCutBlock0385.checked⟩,⟨TerminalIntegerCutBlock0386.catalog,TerminalIntegerCutBlock0386.rows,TerminalIntegerCutBlock0386.checked⟩,⟨TerminalIntegerCutBlock0387.catalog,TerminalIntegerCutBlock0387.rows,TerminalIntegerCutBlock0387.checked⟩,⟨TerminalIntegerCutBlock0388.catalog,TerminalIntegerCutBlock0388.rows,TerminalIntegerCutBlock0388.checked⟩,⟨TerminalIntegerCutBlock0389.catalog,TerminalIntegerCutBlock0389.rows,TerminalIntegerCutBlock0389.checked⟩,⟨TerminalIntegerCutBlock0390.catalog,TerminalIntegerCutBlock0390.rows,TerminalIntegerCutBlock0390.checked⟩,⟨TerminalIntegerCutBlock0391.catalog,TerminalIntegerCutBlock0391.rows,TerminalIntegerCutBlock0391.checked⟩,⟨TerminalIntegerCutBlock0392.catalog,TerminalIntegerCutBlock0392.rows,TerminalIntegerCutBlock0392.checked⟩,⟨TerminalIntegerCutBlock0393.catalog,TerminalIntegerCutBlock0393.rows,TerminalIntegerCutBlock0393.checked⟩,⟨TerminalIntegerCutBlock0394.catalog,TerminalIntegerCutBlock0394.rows,TerminalIntegerCutBlock0394.checked⟩,⟨TerminalIntegerCutBlock0395.catalog,TerminalIntegerCutBlock0395.rows,TerminalIntegerCutBlock0395.checked⟩,⟨TerminalIntegerCutBlock0396.catalog,TerminalIntegerCutBlock0396.rows,TerminalIntegerCutBlock0396.checked⟩,⟨TerminalIntegerCutBlock0397.catalog,TerminalIntegerCutBlock0397.rows,TerminalIntegerCutBlock0397.checked⟩,⟨TerminalIntegerCutBlock0398.catalog,TerminalIntegerCutBlock0398.rows,TerminalIntegerCutBlock0398.checked⟩,⟨TerminalIntegerCutBlock0399.catalog,TerminalIntegerCutBlock0399.rows,TerminalIntegerCutBlock0399.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0384.catalog,TerminalIntegerCutBlock0384.rows,TerminalIntegerCutBlock0384.checked⟩) (Block0384.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0385.catalog,TerminalIntegerCutBlock0385.rows,TerminalIntegerCutBlock0385.checked⟩) (Block0385.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0386.catalog,TerminalIntegerCutBlock0386.rows,TerminalIntegerCutBlock0386.checked⟩) (Block0386.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0387.catalog,TerminalIntegerCutBlock0387.rows,TerminalIntegerCutBlock0387.checked⟩) (Block0387.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0388.catalog,TerminalIntegerCutBlock0388.rows,TerminalIntegerCutBlock0388.checked⟩) (Block0388.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0389.catalog,TerminalIntegerCutBlock0389.rows,TerminalIntegerCutBlock0389.checked⟩) (Block0389.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0390.catalog,TerminalIntegerCutBlock0390.rows,TerminalIntegerCutBlock0390.checked⟩) (Block0390.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0391.catalog,TerminalIntegerCutBlock0391.rows,TerminalIntegerCutBlock0391.checked⟩) (Block0391.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0392.catalog,TerminalIntegerCutBlock0392.rows,TerminalIntegerCutBlock0392.checked⟩) (Block0392.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0393.catalog,TerminalIntegerCutBlock0393.rows,TerminalIntegerCutBlock0393.checked⟩) (Block0393.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0394.catalog,TerminalIntegerCutBlock0394.rows,TerminalIntegerCutBlock0394.checked⟩) (Block0394.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0395.catalog,TerminalIntegerCutBlock0395.rows,TerminalIntegerCutBlock0395.checked⟩) (Block0395.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0396.catalog,TerminalIntegerCutBlock0396.rows,TerminalIntegerCutBlock0396.checked⟩) (Block0396.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0397.catalog,TerminalIntegerCutBlock0397.rows,TerminalIntegerCutBlock0397.checked⟩) (Block0397.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0398.catalog,TerminalIntegerCutBlock0398.rows,TerminalIntegerCutBlock0398.checked⟩) (Block0398.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0399.catalog,TerminalIntegerCutBlock0399.rows,TerminalIntegerCutBlock0399.checked⟩) (Block0399.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group24
