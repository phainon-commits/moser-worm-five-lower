import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0528
import Cloud.Geometry.Block0529
import Cloud.Geometry.Block0530
import Cloud.Geometry.Block0531
import Cloud.Geometry.Block0532
import Cloud.Geometry.Block0533
import Cloud.Geometry.Block0534
import Cloud.Geometry.Block0535
import Cloud.Geometry.Block0536
import Cloud.Geometry.Block0537
import Cloud.Geometry.Block0538
import Cloud.Geometry.Block0539
import Cloud.Geometry.Block0540
import Cloud.Geometry.Block0541
import Cloud.Geometry.Block0542
import Cloud.Geometry.Block0543
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group33
def group : List Block := [⟨TerminalIntegerCutBlock0528.catalog,TerminalIntegerCutBlock0528.rows,TerminalIntegerCutBlock0528.checked⟩,⟨TerminalIntegerCutBlock0529.catalog,TerminalIntegerCutBlock0529.rows,TerminalIntegerCutBlock0529.checked⟩,⟨TerminalIntegerCutBlock0530.catalog,TerminalIntegerCutBlock0530.rows,TerminalIntegerCutBlock0530.checked⟩,⟨TerminalIntegerCutBlock0531.catalog,TerminalIntegerCutBlock0531.rows,TerminalIntegerCutBlock0531.checked⟩,⟨TerminalIntegerCutBlock0532.catalog,TerminalIntegerCutBlock0532.rows,TerminalIntegerCutBlock0532.checked⟩,⟨TerminalIntegerCutBlock0533.catalog,TerminalIntegerCutBlock0533.rows,TerminalIntegerCutBlock0533.checked⟩,⟨TerminalIntegerCutBlock0534.catalog,TerminalIntegerCutBlock0534.rows,TerminalIntegerCutBlock0534.checked⟩,⟨TerminalIntegerCutBlock0535.catalog,TerminalIntegerCutBlock0535.rows,TerminalIntegerCutBlock0535.checked⟩,⟨TerminalIntegerCutBlock0536.catalog,TerminalIntegerCutBlock0536.rows,TerminalIntegerCutBlock0536.checked⟩,⟨TerminalIntegerCutBlock0537.catalog,TerminalIntegerCutBlock0537.rows,TerminalIntegerCutBlock0537.checked⟩,⟨TerminalIntegerCutBlock0538.catalog,TerminalIntegerCutBlock0538.rows,TerminalIntegerCutBlock0538.checked⟩,⟨TerminalIntegerCutBlock0539.catalog,TerminalIntegerCutBlock0539.rows,TerminalIntegerCutBlock0539.checked⟩,⟨TerminalIntegerCutBlock0540.catalog,TerminalIntegerCutBlock0540.rows,TerminalIntegerCutBlock0540.checked⟩,⟨TerminalIntegerCutBlock0541.catalog,TerminalIntegerCutBlock0541.rows,TerminalIntegerCutBlock0541.checked⟩,⟨TerminalIntegerCutBlock0542.catalog,TerminalIntegerCutBlock0542.rows,TerminalIntegerCutBlock0542.checked⟩,⟨TerminalIntegerCutBlock0543.catalog,TerminalIntegerCutBlock0543.rows,TerminalIntegerCutBlock0543.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0528.catalog,TerminalIntegerCutBlock0528.rows,TerminalIntegerCutBlock0528.checked⟩) (Block0528.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0529.catalog,TerminalIntegerCutBlock0529.rows,TerminalIntegerCutBlock0529.checked⟩) (Block0529.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0530.catalog,TerminalIntegerCutBlock0530.rows,TerminalIntegerCutBlock0530.checked⟩) (Block0530.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0531.catalog,TerminalIntegerCutBlock0531.rows,TerminalIntegerCutBlock0531.checked⟩) (Block0531.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0532.catalog,TerminalIntegerCutBlock0532.rows,TerminalIntegerCutBlock0532.checked⟩) (Block0532.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0533.catalog,TerminalIntegerCutBlock0533.rows,TerminalIntegerCutBlock0533.checked⟩) (Block0533.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0534.catalog,TerminalIntegerCutBlock0534.rows,TerminalIntegerCutBlock0534.checked⟩) (Block0534.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0535.catalog,TerminalIntegerCutBlock0535.rows,TerminalIntegerCutBlock0535.checked⟩) (Block0535.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0536.catalog,TerminalIntegerCutBlock0536.rows,TerminalIntegerCutBlock0536.checked⟩) (Block0536.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0537.catalog,TerminalIntegerCutBlock0537.rows,TerminalIntegerCutBlock0537.checked⟩) (Block0537.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0538.catalog,TerminalIntegerCutBlock0538.rows,TerminalIntegerCutBlock0538.checked⟩) (Block0538.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0539.catalog,TerminalIntegerCutBlock0539.rows,TerminalIntegerCutBlock0539.checked⟩) (Block0539.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0540.catalog,TerminalIntegerCutBlock0540.rows,TerminalIntegerCutBlock0540.checked⟩) (Block0540.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0541.catalog,TerminalIntegerCutBlock0541.rows,TerminalIntegerCutBlock0541.checked⟩) (Block0541.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0542.catalog,TerminalIntegerCutBlock0542.rows,TerminalIntegerCutBlock0542.checked⟩) (Block0542.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0543.catalog,TerminalIntegerCutBlock0543.rows,TerminalIntegerCutBlock0543.checked⟩) (Block0543.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group33
