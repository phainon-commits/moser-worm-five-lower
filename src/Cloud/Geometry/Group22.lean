import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0352
import Cloud.Geometry.Block0353
import Cloud.Geometry.Block0354
import Cloud.Geometry.Block0355
import Cloud.Geometry.Block0356
import Cloud.Geometry.Block0357
import Cloud.Geometry.Block0358
import Cloud.Geometry.Block0359
import Cloud.Geometry.Block0360
import Cloud.Geometry.Block0361
import Cloud.Geometry.Block0362
import Cloud.Geometry.Block0363
import Cloud.Geometry.Block0364
import Cloud.Geometry.Block0365
import Cloud.Geometry.Block0366
import Cloud.Geometry.Block0367
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group22
def group : List Block := [⟨TerminalIntegerCutBlock0352.catalog,TerminalIntegerCutBlock0352.rows,TerminalIntegerCutBlock0352.checked⟩,⟨TerminalIntegerCutBlock0353.catalog,TerminalIntegerCutBlock0353.rows,TerminalIntegerCutBlock0353.checked⟩,⟨TerminalIntegerCutBlock0354.catalog,TerminalIntegerCutBlock0354.rows,TerminalIntegerCutBlock0354.checked⟩,⟨TerminalIntegerCutBlock0355.catalog,TerminalIntegerCutBlock0355.rows,TerminalIntegerCutBlock0355.checked⟩,⟨TerminalIntegerCutBlock0356.catalog,TerminalIntegerCutBlock0356.rows,TerminalIntegerCutBlock0356.checked⟩,⟨TerminalIntegerCutBlock0357.catalog,TerminalIntegerCutBlock0357.rows,TerminalIntegerCutBlock0357.checked⟩,⟨TerminalIntegerCutBlock0358.catalog,TerminalIntegerCutBlock0358.rows,TerminalIntegerCutBlock0358.checked⟩,⟨TerminalIntegerCutBlock0359.catalog,TerminalIntegerCutBlock0359.rows,TerminalIntegerCutBlock0359.checked⟩,⟨TerminalIntegerCutBlock0360.catalog,TerminalIntegerCutBlock0360.rows,TerminalIntegerCutBlock0360.checked⟩,⟨TerminalIntegerCutBlock0361.catalog,TerminalIntegerCutBlock0361.rows,TerminalIntegerCutBlock0361.checked⟩,⟨TerminalIntegerCutBlock0362.catalog,TerminalIntegerCutBlock0362.rows,TerminalIntegerCutBlock0362.checked⟩,⟨TerminalIntegerCutBlock0363.catalog,TerminalIntegerCutBlock0363.rows,TerminalIntegerCutBlock0363.checked⟩,⟨TerminalIntegerCutBlock0364.catalog,TerminalIntegerCutBlock0364.rows,TerminalIntegerCutBlock0364.checked⟩,⟨TerminalIntegerCutBlock0365.catalog,TerminalIntegerCutBlock0365.rows,TerminalIntegerCutBlock0365.checked⟩,⟨TerminalIntegerCutBlock0366.catalog,TerminalIntegerCutBlock0366.rows,TerminalIntegerCutBlock0366.checked⟩,⟨TerminalIntegerCutBlock0367.catalog,TerminalIntegerCutBlock0367.rows,TerminalIntegerCutBlock0367.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0352.catalog,TerminalIntegerCutBlock0352.rows,TerminalIntegerCutBlock0352.checked⟩) (Block0352.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0353.catalog,TerminalIntegerCutBlock0353.rows,TerminalIntegerCutBlock0353.checked⟩) (Block0353.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0354.catalog,TerminalIntegerCutBlock0354.rows,TerminalIntegerCutBlock0354.checked⟩) (Block0354.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0355.catalog,TerminalIntegerCutBlock0355.rows,TerminalIntegerCutBlock0355.checked⟩) (Block0355.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0356.catalog,TerminalIntegerCutBlock0356.rows,TerminalIntegerCutBlock0356.checked⟩) (Block0356.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0357.catalog,TerminalIntegerCutBlock0357.rows,TerminalIntegerCutBlock0357.checked⟩) (Block0357.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0358.catalog,TerminalIntegerCutBlock0358.rows,TerminalIntegerCutBlock0358.checked⟩) (Block0358.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0359.catalog,TerminalIntegerCutBlock0359.rows,TerminalIntegerCutBlock0359.checked⟩) (Block0359.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0360.catalog,TerminalIntegerCutBlock0360.rows,TerminalIntegerCutBlock0360.checked⟩) (Block0360.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0361.catalog,TerminalIntegerCutBlock0361.rows,TerminalIntegerCutBlock0361.checked⟩) (Block0361.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0362.catalog,TerminalIntegerCutBlock0362.rows,TerminalIntegerCutBlock0362.checked⟩) (Block0362.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0363.catalog,TerminalIntegerCutBlock0363.rows,TerminalIntegerCutBlock0363.checked⟩) (Block0363.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0364.catalog,TerminalIntegerCutBlock0364.rows,TerminalIntegerCutBlock0364.checked⟩) (Block0364.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0365.catalog,TerminalIntegerCutBlock0365.rows,TerminalIntegerCutBlock0365.checked⟩) (Block0365.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0366.catalog,TerminalIntegerCutBlock0366.rows,TerminalIntegerCutBlock0366.checked⟩) (Block0366.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0367.catalog,TerminalIntegerCutBlock0367.rows,TerminalIntegerCutBlock0367.checked⟩) (Block0367.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group22
