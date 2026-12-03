import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0368
import Cloud.Geometry.Block0369
import Cloud.Geometry.Block0370
import Cloud.Geometry.Block0371
import Cloud.Geometry.Block0372
import Cloud.Geometry.Block0373
import Cloud.Geometry.Block0374
import Cloud.Geometry.Block0375
import Cloud.Geometry.Block0376
import Cloud.Geometry.Block0377
import Cloud.Geometry.Block0378
import Cloud.Geometry.Block0379
import Cloud.Geometry.Block0380
import Cloud.Geometry.Block0381
import Cloud.Geometry.Block0382
import Cloud.Geometry.Block0383
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group23
def group : List Block := [⟨TerminalIntegerCutBlock0368.catalog,TerminalIntegerCutBlock0368.rows,TerminalIntegerCutBlock0368.checked⟩,⟨TerminalIntegerCutBlock0369.catalog,TerminalIntegerCutBlock0369.rows,TerminalIntegerCutBlock0369.checked⟩,⟨TerminalIntegerCutBlock0370.catalog,TerminalIntegerCutBlock0370.rows,TerminalIntegerCutBlock0370.checked⟩,⟨TerminalIntegerCutBlock0371.catalog,TerminalIntegerCutBlock0371.rows,TerminalIntegerCutBlock0371.checked⟩,⟨TerminalIntegerCutBlock0372.catalog,TerminalIntegerCutBlock0372.rows,TerminalIntegerCutBlock0372.checked⟩,⟨TerminalIntegerCutBlock0373.catalog,TerminalIntegerCutBlock0373.rows,TerminalIntegerCutBlock0373.checked⟩,⟨TerminalIntegerCutBlock0374.catalog,TerminalIntegerCutBlock0374.rows,TerminalIntegerCutBlock0374.checked⟩,⟨TerminalIntegerCutBlock0375.catalog,TerminalIntegerCutBlock0375.rows,TerminalIntegerCutBlock0375.checked⟩,⟨TerminalIntegerCutBlock0376.catalog,TerminalIntegerCutBlock0376.rows,TerminalIntegerCutBlock0376.checked⟩,⟨TerminalIntegerCutBlock0377.catalog,TerminalIntegerCutBlock0377.rows,TerminalIntegerCutBlock0377.checked⟩,⟨TerminalIntegerCutBlock0378.catalog,TerminalIntegerCutBlock0378.rows,TerminalIntegerCutBlock0378.checked⟩,⟨TerminalIntegerCutBlock0379.catalog,TerminalIntegerCutBlock0379.rows,TerminalIntegerCutBlock0379.checked⟩,⟨TerminalIntegerCutBlock0380.catalog,TerminalIntegerCutBlock0380.rows,TerminalIntegerCutBlock0380.checked⟩,⟨TerminalIntegerCutBlock0381.catalog,TerminalIntegerCutBlock0381.rows,TerminalIntegerCutBlock0381.checked⟩,⟨TerminalIntegerCutBlock0382.catalog,TerminalIntegerCutBlock0382.rows,TerminalIntegerCutBlock0382.checked⟩,⟨TerminalIntegerCutBlock0383.catalog,TerminalIntegerCutBlock0383.rows,TerminalIntegerCutBlock0383.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0368.catalog,TerminalIntegerCutBlock0368.rows,TerminalIntegerCutBlock0368.checked⟩) (Block0368.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0369.catalog,TerminalIntegerCutBlock0369.rows,TerminalIntegerCutBlock0369.checked⟩) (Block0369.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0370.catalog,TerminalIntegerCutBlock0370.rows,TerminalIntegerCutBlock0370.checked⟩) (Block0370.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0371.catalog,TerminalIntegerCutBlock0371.rows,TerminalIntegerCutBlock0371.checked⟩) (Block0371.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0372.catalog,TerminalIntegerCutBlock0372.rows,TerminalIntegerCutBlock0372.checked⟩) (Block0372.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0373.catalog,TerminalIntegerCutBlock0373.rows,TerminalIntegerCutBlock0373.checked⟩) (Block0373.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0374.catalog,TerminalIntegerCutBlock0374.rows,TerminalIntegerCutBlock0374.checked⟩) (Block0374.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0375.catalog,TerminalIntegerCutBlock0375.rows,TerminalIntegerCutBlock0375.checked⟩) (Block0375.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0376.catalog,TerminalIntegerCutBlock0376.rows,TerminalIntegerCutBlock0376.checked⟩) (Block0376.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0377.catalog,TerminalIntegerCutBlock0377.rows,TerminalIntegerCutBlock0377.checked⟩) (Block0377.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0378.catalog,TerminalIntegerCutBlock0378.rows,TerminalIntegerCutBlock0378.checked⟩) (Block0378.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0379.catalog,TerminalIntegerCutBlock0379.rows,TerminalIntegerCutBlock0379.checked⟩) (Block0379.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0380.catalog,TerminalIntegerCutBlock0380.rows,TerminalIntegerCutBlock0380.checked⟩) (Block0380.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0381.catalog,TerminalIntegerCutBlock0381.rows,TerminalIntegerCutBlock0381.checked⟩) (Block0381.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0382.catalog,TerminalIntegerCutBlock0382.rows,TerminalIntegerCutBlock0382.checked⟩) (Block0382.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0383.catalog,TerminalIntegerCutBlock0383.rows,TerminalIntegerCutBlock0383.checked⟩) (Block0383.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group23
