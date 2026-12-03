import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0320
import Cloud.Geometry.Block0321
import Cloud.Geometry.Block0322
import Cloud.Geometry.Block0323
import Cloud.Geometry.Block0324
import Cloud.Geometry.Block0325
import Cloud.Geometry.Block0326
import Cloud.Geometry.Block0327
import Cloud.Geometry.Block0328
import Cloud.Geometry.Block0329
import Cloud.Geometry.Block0330
import Cloud.Geometry.Block0331
import Cloud.Geometry.Block0332
import Cloud.Geometry.Block0333
import Cloud.Geometry.Block0334
import Cloud.Geometry.Block0335
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group20
def group : List Block := [⟨TerminalIntegerCutBlock0320.catalog,TerminalIntegerCutBlock0320.rows,TerminalIntegerCutBlock0320.checked⟩,⟨TerminalIntegerCutBlock0321.catalog,TerminalIntegerCutBlock0321.rows,TerminalIntegerCutBlock0321.checked⟩,⟨TerminalIntegerCutBlock0322.catalog,TerminalIntegerCutBlock0322.rows,TerminalIntegerCutBlock0322.checked⟩,⟨TerminalIntegerCutBlock0323.catalog,TerminalIntegerCutBlock0323.rows,TerminalIntegerCutBlock0323.checked⟩,⟨TerminalIntegerCutBlock0324.catalog,TerminalIntegerCutBlock0324.rows,TerminalIntegerCutBlock0324.checked⟩,⟨TerminalIntegerCutBlock0325.catalog,TerminalIntegerCutBlock0325.rows,TerminalIntegerCutBlock0325.checked⟩,⟨TerminalIntegerCutBlock0326.catalog,TerminalIntegerCutBlock0326.rows,TerminalIntegerCutBlock0326.checked⟩,⟨TerminalIntegerCutBlock0327.catalog,TerminalIntegerCutBlock0327.rows,TerminalIntegerCutBlock0327.checked⟩,⟨TerminalIntegerCutBlock0328.catalog,TerminalIntegerCutBlock0328.rows,TerminalIntegerCutBlock0328.checked⟩,⟨TerminalIntegerCutBlock0329.catalog,TerminalIntegerCutBlock0329.rows,TerminalIntegerCutBlock0329.checked⟩,⟨TerminalIntegerCutBlock0330.catalog,TerminalIntegerCutBlock0330.rows,TerminalIntegerCutBlock0330.checked⟩,⟨TerminalIntegerCutBlock0331.catalog,TerminalIntegerCutBlock0331.rows,TerminalIntegerCutBlock0331.checked⟩,⟨TerminalIntegerCutBlock0332.catalog,TerminalIntegerCutBlock0332.rows,TerminalIntegerCutBlock0332.checked⟩,⟨TerminalIntegerCutBlock0333.catalog,TerminalIntegerCutBlock0333.rows,TerminalIntegerCutBlock0333.checked⟩,⟨TerminalIntegerCutBlock0334.catalog,TerminalIntegerCutBlock0334.rows,TerminalIntegerCutBlock0334.checked⟩,⟨TerminalIntegerCutBlock0335.catalog,TerminalIntegerCutBlock0335.rows,TerminalIntegerCutBlock0335.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0320.catalog,TerminalIntegerCutBlock0320.rows,TerminalIntegerCutBlock0320.checked⟩) (Block0320.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0321.catalog,TerminalIntegerCutBlock0321.rows,TerminalIntegerCutBlock0321.checked⟩) (Block0321.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0322.catalog,TerminalIntegerCutBlock0322.rows,TerminalIntegerCutBlock0322.checked⟩) (Block0322.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0323.catalog,TerminalIntegerCutBlock0323.rows,TerminalIntegerCutBlock0323.checked⟩) (Block0323.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0324.catalog,TerminalIntegerCutBlock0324.rows,TerminalIntegerCutBlock0324.checked⟩) (Block0324.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0325.catalog,TerminalIntegerCutBlock0325.rows,TerminalIntegerCutBlock0325.checked⟩) (Block0325.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0326.catalog,TerminalIntegerCutBlock0326.rows,TerminalIntegerCutBlock0326.checked⟩) (Block0326.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0327.catalog,TerminalIntegerCutBlock0327.rows,TerminalIntegerCutBlock0327.checked⟩) (Block0327.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0328.catalog,TerminalIntegerCutBlock0328.rows,TerminalIntegerCutBlock0328.checked⟩) (Block0328.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0329.catalog,TerminalIntegerCutBlock0329.rows,TerminalIntegerCutBlock0329.checked⟩) (Block0329.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0330.catalog,TerminalIntegerCutBlock0330.rows,TerminalIntegerCutBlock0330.checked⟩) (Block0330.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0331.catalog,TerminalIntegerCutBlock0331.rows,TerminalIntegerCutBlock0331.checked⟩) (Block0331.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0332.catalog,TerminalIntegerCutBlock0332.rows,TerminalIntegerCutBlock0332.checked⟩) (Block0332.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0333.catalog,TerminalIntegerCutBlock0333.rows,TerminalIntegerCutBlock0333.checked⟩) (Block0333.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0334.catalog,TerminalIntegerCutBlock0334.rows,TerminalIntegerCutBlock0334.checked⟩) (Block0334.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0335.catalog,TerminalIntegerCutBlock0335.rows,TerminalIntegerCutBlock0335.checked⟩) (Block0335.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group20
