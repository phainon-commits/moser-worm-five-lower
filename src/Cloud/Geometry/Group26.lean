import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0416
import Cloud.Geometry.Block0417
import Cloud.Geometry.Block0418
import Cloud.Geometry.Block0419
import Cloud.Geometry.Block0420
import Cloud.Geometry.Block0421
import Cloud.Geometry.Block0422
import Cloud.Geometry.Block0423
import Cloud.Geometry.Block0424
import Cloud.Geometry.Block0425
import Cloud.Geometry.Block0426
import Cloud.Geometry.Block0427
import Cloud.Geometry.Block0428
import Cloud.Geometry.Block0429
import Cloud.Geometry.Block0430
import Cloud.Geometry.Block0431
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group26
def group : List Block := [⟨TerminalIntegerCutBlock0416.catalog,TerminalIntegerCutBlock0416.rows,TerminalIntegerCutBlock0416.checked⟩,⟨TerminalIntegerCutBlock0417.catalog,TerminalIntegerCutBlock0417.rows,TerminalIntegerCutBlock0417.checked⟩,⟨TerminalIntegerCutBlock0418.catalog,TerminalIntegerCutBlock0418.rows,TerminalIntegerCutBlock0418.checked⟩,⟨TerminalIntegerCutBlock0419.catalog,TerminalIntegerCutBlock0419.rows,TerminalIntegerCutBlock0419.checked⟩,⟨TerminalIntegerCutBlock0420.catalog,TerminalIntegerCutBlock0420.rows,TerminalIntegerCutBlock0420.checked⟩,⟨TerminalIntegerCutBlock0421.catalog,TerminalIntegerCutBlock0421.rows,TerminalIntegerCutBlock0421.checked⟩,⟨TerminalIntegerCutBlock0422.catalog,TerminalIntegerCutBlock0422.rows,TerminalIntegerCutBlock0422.checked⟩,⟨TerminalIntegerCutBlock0423.catalog,TerminalIntegerCutBlock0423.rows,TerminalIntegerCutBlock0423.checked⟩,⟨TerminalIntegerCutBlock0424.catalog,TerminalIntegerCutBlock0424.rows,TerminalIntegerCutBlock0424.checked⟩,⟨TerminalIntegerCutBlock0425.catalog,TerminalIntegerCutBlock0425.rows,TerminalIntegerCutBlock0425.checked⟩,⟨TerminalIntegerCutBlock0426.catalog,TerminalIntegerCutBlock0426.rows,TerminalIntegerCutBlock0426.checked⟩,⟨TerminalIntegerCutBlock0427.catalog,TerminalIntegerCutBlock0427.rows,TerminalIntegerCutBlock0427.checked⟩,⟨TerminalIntegerCutBlock0428.catalog,TerminalIntegerCutBlock0428.rows,TerminalIntegerCutBlock0428.checked⟩,⟨TerminalIntegerCutBlock0429.catalog,TerminalIntegerCutBlock0429.rows,TerminalIntegerCutBlock0429.checked⟩,⟨TerminalIntegerCutBlock0430.catalog,TerminalIntegerCutBlock0430.rows,TerminalIntegerCutBlock0430.checked⟩,⟨TerminalIntegerCutBlock0431.catalog,TerminalIntegerCutBlock0431.rows,TerminalIntegerCutBlock0431.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0416.catalog,TerminalIntegerCutBlock0416.rows,TerminalIntegerCutBlock0416.checked⟩) (Block0416.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0417.catalog,TerminalIntegerCutBlock0417.rows,TerminalIntegerCutBlock0417.checked⟩) (Block0417.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0418.catalog,TerminalIntegerCutBlock0418.rows,TerminalIntegerCutBlock0418.checked⟩) (Block0418.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0419.catalog,TerminalIntegerCutBlock0419.rows,TerminalIntegerCutBlock0419.checked⟩) (Block0419.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0420.catalog,TerminalIntegerCutBlock0420.rows,TerminalIntegerCutBlock0420.checked⟩) (Block0420.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0421.catalog,TerminalIntegerCutBlock0421.rows,TerminalIntegerCutBlock0421.checked⟩) (Block0421.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0422.catalog,TerminalIntegerCutBlock0422.rows,TerminalIntegerCutBlock0422.checked⟩) (Block0422.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0423.catalog,TerminalIntegerCutBlock0423.rows,TerminalIntegerCutBlock0423.checked⟩) (Block0423.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0424.catalog,TerminalIntegerCutBlock0424.rows,TerminalIntegerCutBlock0424.checked⟩) (Block0424.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0425.catalog,TerminalIntegerCutBlock0425.rows,TerminalIntegerCutBlock0425.checked⟩) (Block0425.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0426.catalog,TerminalIntegerCutBlock0426.rows,TerminalIntegerCutBlock0426.checked⟩) (Block0426.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0427.catalog,TerminalIntegerCutBlock0427.rows,TerminalIntegerCutBlock0427.checked⟩) (Block0427.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0428.catalog,TerminalIntegerCutBlock0428.rows,TerminalIntegerCutBlock0428.checked⟩) (Block0428.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0429.catalog,TerminalIntegerCutBlock0429.rows,TerminalIntegerCutBlock0429.checked⟩) (Block0429.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0430.catalog,TerminalIntegerCutBlock0430.rows,TerminalIntegerCutBlock0430.checked⟩) (Block0430.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0431.catalog,TerminalIntegerCutBlock0431.rows,TerminalIntegerCutBlock0431.checked⟩) (Block0431.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group26
