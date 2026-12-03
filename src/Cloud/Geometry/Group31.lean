import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0496
import Cloud.Geometry.Block0497
import Cloud.Geometry.Block0498
import Cloud.Geometry.Block0499
import Cloud.Geometry.Block0500
import Cloud.Geometry.Block0501
import Cloud.Geometry.Block0502
import Cloud.Geometry.Block0503
import Cloud.Geometry.Block0504
import Cloud.Geometry.Block0505
import Cloud.Geometry.Block0506
import Cloud.Geometry.Block0507
import Cloud.Geometry.Block0508
import Cloud.Geometry.Block0509
import Cloud.Geometry.Block0510
import Cloud.Geometry.Block0511
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group31
def group : List Block := [⟨TerminalIntegerCutBlock0496.catalog,TerminalIntegerCutBlock0496.rows,TerminalIntegerCutBlock0496.checked⟩,⟨TerminalIntegerCutBlock0497.catalog,TerminalIntegerCutBlock0497.rows,TerminalIntegerCutBlock0497.checked⟩,⟨TerminalIntegerCutBlock0498.catalog,TerminalIntegerCutBlock0498.rows,TerminalIntegerCutBlock0498.checked⟩,⟨TerminalIntegerCutBlock0499.catalog,TerminalIntegerCutBlock0499.rows,TerminalIntegerCutBlock0499.checked⟩,⟨TerminalIntegerCutBlock0500.catalog,TerminalIntegerCutBlock0500.rows,TerminalIntegerCutBlock0500.checked⟩,⟨TerminalIntegerCutBlock0501.catalog,TerminalIntegerCutBlock0501.rows,TerminalIntegerCutBlock0501.checked⟩,⟨TerminalIntegerCutBlock0502.catalog,TerminalIntegerCutBlock0502.rows,TerminalIntegerCutBlock0502.checked⟩,⟨TerminalIntegerCutBlock0503.catalog,TerminalIntegerCutBlock0503.rows,TerminalIntegerCutBlock0503.checked⟩,⟨TerminalIntegerCutBlock0504.catalog,TerminalIntegerCutBlock0504.rows,TerminalIntegerCutBlock0504.checked⟩,⟨TerminalIntegerCutBlock0505.catalog,TerminalIntegerCutBlock0505.rows,TerminalIntegerCutBlock0505.checked⟩,⟨TerminalIntegerCutBlock0506.catalog,TerminalIntegerCutBlock0506.rows,TerminalIntegerCutBlock0506.checked⟩,⟨TerminalIntegerCutBlock0507.catalog,TerminalIntegerCutBlock0507.rows,TerminalIntegerCutBlock0507.checked⟩,⟨TerminalIntegerCutBlock0508.catalog,TerminalIntegerCutBlock0508.rows,TerminalIntegerCutBlock0508.checked⟩,⟨TerminalIntegerCutBlock0509.catalog,TerminalIntegerCutBlock0509.rows,TerminalIntegerCutBlock0509.checked⟩,⟨TerminalIntegerCutBlock0510.catalog,TerminalIntegerCutBlock0510.rows,TerminalIntegerCutBlock0510.checked⟩,⟨TerminalIntegerCutBlock0511.catalog,TerminalIntegerCutBlock0511.rows,TerminalIntegerCutBlock0511.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0496.catalog,TerminalIntegerCutBlock0496.rows,TerminalIntegerCutBlock0496.checked⟩) (Block0496.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0497.catalog,TerminalIntegerCutBlock0497.rows,TerminalIntegerCutBlock0497.checked⟩) (Block0497.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0498.catalog,TerminalIntegerCutBlock0498.rows,TerminalIntegerCutBlock0498.checked⟩) (Block0498.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0499.catalog,TerminalIntegerCutBlock0499.rows,TerminalIntegerCutBlock0499.checked⟩) (Block0499.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0500.catalog,TerminalIntegerCutBlock0500.rows,TerminalIntegerCutBlock0500.checked⟩) (Block0500.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0501.catalog,TerminalIntegerCutBlock0501.rows,TerminalIntegerCutBlock0501.checked⟩) (Block0501.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0502.catalog,TerminalIntegerCutBlock0502.rows,TerminalIntegerCutBlock0502.checked⟩) (Block0502.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0503.catalog,TerminalIntegerCutBlock0503.rows,TerminalIntegerCutBlock0503.checked⟩) (Block0503.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0504.catalog,TerminalIntegerCutBlock0504.rows,TerminalIntegerCutBlock0504.checked⟩) (Block0504.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0505.catalog,TerminalIntegerCutBlock0505.rows,TerminalIntegerCutBlock0505.checked⟩) (Block0505.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0506.catalog,TerminalIntegerCutBlock0506.rows,TerminalIntegerCutBlock0506.checked⟩) (Block0506.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0507.catalog,TerminalIntegerCutBlock0507.rows,TerminalIntegerCutBlock0507.checked⟩) (Block0507.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0508.catalog,TerminalIntegerCutBlock0508.rows,TerminalIntegerCutBlock0508.checked⟩) (Block0508.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0509.catalog,TerminalIntegerCutBlock0509.rows,TerminalIntegerCutBlock0509.checked⟩) (Block0509.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0510.catalog,TerminalIntegerCutBlock0510.rows,TerminalIntegerCutBlock0510.checked⟩) (Block0510.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0511.catalog,TerminalIntegerCutBlock0511.rows,TerminalIntegerCutBlock0511.checked⟩) (Block0511.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group31
