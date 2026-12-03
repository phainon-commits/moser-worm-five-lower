import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0336
import Cloud.Geometry.Block0337
import Cloud.Geometry.Block0338
import Cloud.Geometry.Block0339
import Cloud.Geometry.Block0340
import Cloud.Geometry.Block0341
import Cloud.Geometry.Block0342
import Cloud.Geometry.Block0343
import Cloud.Geometry.Block0344
import Cloud.Geometry.Block0345
import Cloud.Geometry.Block0346
import Cloud.Geometry.Block0347
import Cloud.Geometry.Block0348
import Cloud.Geometry.Block0349
import Cloud.Geometry.Block0350
import Cloud.Geometry.Block0351
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group21
def group : List Block := [⟨TerminalIntegerCutBlock0336.catalog,TerminalIntegerCutBlock0336.rows,TerminalIntegerCutBlock0336.checked⟩,⟨TerminalIntegerCutBlock0337.catalog,TerminalIntegerCutBlock0337.rows,TerminalIntegerCutBlock0337.checked⟩,⟨TerminalIntegerCutBlock0338.catalog,TerminalIntegerCutBlock0338.rows,TerminalIntegerCutBlock0338.checked⟩,⟨TerminalIntegerCutBlock0339.catalog,TerminalIntegerCutBlock0339.rows,TerminalIntegerCutBlock0339.checked⟩,⟨TerminalIntegerCutBlock0340.catalog,TerminalIntegerCutBlock0340.rows,TerminalIntegerCutBlock0340.checked⟩,⟨TerminalIntegerCutBlock0341.catalog,TerminalIntegerCutBlock0341.rows,TerminalIntegerCutBlock0341.checked⟩,⟨TerminalIntegerCutBlock0342.catalog,TerminalIntegerCutBlock0342.rows,TerminalIntegerCutBlock0342.checked⟩,⟨TerminalIntegerCutBlock0343.catalog,TerminalIntegerCutBlock0343.rows,TerminalIntegerCutBlock0343.checked⟩,⟨TerminalIntegerCutBlock0344.catalog,TerminalIntegerCutBlock0344.rows,TerminalIntegerCutBlock0344.checked⟩,⟨TerminalIntegerCutBlock0345.catalog,TerminalIntegerCutBlock0345.rows,TerminalIntegerCutBlock0345.checked⟩,⟨TerminalIntegerCutBlock0346.catalog,TerminalIntegerCutBlock0346.rows,TerminalIntegerCutBlock0346.checked⟩,⟨TerminalIntegerCutBlock0347.catalog,TerminalIntegerCutBlock0347.rows,TerminalIntegerCutBlock0347.checked⟩,⟨TerminalIntegerCutBlock0348.catalog,TerminalIntegerCutBlock0348.rows,TerminalIntegerCutBlock0348.checked⟩,⟨TerminalIntegerCutBlock0349.catalog,TerminalIntegerCutBlock0349.rows,TerminalIntegerCutBlock0349.checked⟩,⟨TerminalIntegerCutBlock0350.catalog,TerminalIntegerCutBlock0350.rows,TerminalIntegerCutBlock0350.checked⟩,⟨TerminalIntegerCutBlock0351.catalog,TerminalIntegerCutBlock0351.rows,TerminalIntegerCutBlock0351.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0336.catalog,TerminalIntegerCutBlock0336.rows,TerminalIntegerCutBlock0336.checked⟩) (Block0336.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0337.catalog,TerminalIntegerCutBlock0337.rows,TerminalIntegerCutBlock0337.checked⟩) (Block0337.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0338.catalog,TerminalIntegerCutBlock0338.rows,TerminalIntegerCutBlock0338.checked⟩) (Block0338.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0339.catalog,TerminalIntegerCutBlock0339.rows,TerminalIntegerCutBlock0339.checked⟩) (Block0339.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0340.catalog,TerminalIntegerCutBlock0340.rows,TerminalIntegerCutBlock0340.checked⟩) (Block0340.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0341.catalog,TerminalIntegerCutBlock0341.rows,TerminalIntegerCutBlock0341.checked⟩) (Block0341.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0342.catalog,TerminalIntegerCutBlock0342.rows,TerminalIntegerCutBlock0342.checked⟩) (Block0342.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0343.catalog,TerminalIntegerCutBlock0343.rows,TerminalIntegerCutBlock0343.checked⟩) (Block0343.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0344.catalog,TerminalIntegerCutBlock0344.rows,TerminalIntegerCutBlock0344.checked⟩) (Block0344.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0345.catalog,TerminalIntegerCutBlock0345.rows,TerminalIntegerCutBlock0345.checked⟩) (Block0345.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0346.catalog,TerminalIntegerCutBlock0346.rows,TerminalIntegerCutBlock0346.checked⟩) (Block0346.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0347.catalog,TerminalIntegerCutBlock0347.rows,TerminalIntegerCutBlock0347.checked⟩) (Block0347.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0348.catalog,TerminalIntegerCutBlock0348.rows,TerminalIntegerCutBlock0348.checked⟩) (Block0348.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0349.catalog,TerminalIntegerCutBlock0349.rows,TerminalIntegerCutBlock0349.checked⟩) (Block0349.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0350.catalog,TerminalIntegerCutBlock0350.rows,TerminalIntegerCutBlock0350.checked⟩) (Block0350.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0351.catalog,TerminalIntegerCutBlock0351.rows,TerminalIntegerCutBlock0351.checked⟩) (Block0351.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group21
