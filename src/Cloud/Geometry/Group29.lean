import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0464
import Cloud.Geometry.Block0465
import Cloud.Geometry.Block0466
import Cloud.Geometry.Block0467
import Cloud.Geometry.Block0468
import Cloud.Geometry.Block0469
import Cloud.Geometry.Block0470
import Cloud.Geometry.Block0471
import Cloud.Geometry.Block0472
import Cloud.Geometry.Block0473
import Cloud.Geometry.Block0474
import Cloud.Geometry.Block0475
import Cloud.Geometry.Block0476
import Cloud.Geometry.Block0477
import Cloud.Geometry.Block0478
import Cloud.Geometry.Block0479
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group29
def group : List Block := [⟨TerminalIntegerCutBlock0464.catalog,TerminalIntegerCutBlock0464.rows,TerminalIntegerCutBlock0464.checked⟩,⟨TerminalIntegerCutBlock0465.catalog,TerminalIntegerCutBlock0465.rows,TerminalIntegerCutBlock0465.checked⟩,⟨TerminalIntegerCutBlock0466.catalog,TerminalIntegerCutBlock0466.rows,TerminalIntegerCutBlock0466.checked⟩,⟨TerminalIntegerCutBlock0467.catalog,TerminalIntegerCutBlock0467.rows,TerminalIntegerCutBlock0467.checked⟩,⟨TerminalIntegerCutBlock0468.catalog,TerminalIntegerCutBlock0468.rows,TerminalIntegerCutBlock0468.checked⟩,⟨TerminalIntegerCutBlock0469.catalog,TerminalIntegerCutBlock0469.rows,TerminalIntegerCutBlock0469.checked⟩,⟨TerminalIntegerCutBlock0470.catalog,TerminalIntegerCutBlock0470.rows,TerminalIntegerCutBlock0470.checked⟩,⟨TerminalIntegerCutBlock0471.catalog,TerminalIntegerCutBlock0471.rows,TerminalIntegerCutBlock0471.checked⟩,⟨TerminalIntegerCutBlock0472.catalog,TerminalIntegerCutBlock0472.rows,TerminalIntegerCutBlock0472.checked⟩,⟨TerminalIntegerCutBlock0473.catalog,TerminalIntegerCutBlock0473.rows,TerminalIntegerCutBlock0473.checked⟩,⟨TerminalIntegerCutBlock0474.catalog,TerminalIntegerCutBlock0474.rows,TerminalIntegerCutBlock0474.checked⟩,⟨TerminalIntegerCutBlock0475.catalog,TerminalIntegerCutBlock0475.rows,TerminalIntegerCutBlock0475.checked⟩,⟨TerminalIntegerCutBlock0476.catalog,TerminalIntegerCutBlock0476.rows,TerminalIntegerCutBlock0476.checked⟩,⟨TerminalIntegerCutBlock0477.catalog,TerminalIntegerCutBlock0477.rows,TerminalIntegerCutBlock0477.checked⟩,⟨TerminalIntegerCutBlock0478.catalog,TerminalIntegerCutBlock0478.rows,TerminalIntegerCutBlock0478.checked⟩,⟨TerminalIntegerCutBlock0479.catalog,TerminalIntegerCutBlock0479.rows,TerminalIntegerCutBlock0479.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0464.catalog,TerminalIntegerCutBlock0464.rows,TerminalIntegerCutBlock0464.checked⟩) (Block0464.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0465.catalog,TerminalIntegerCutBlock0465.rows,TerminalIntegerCutBlock0465.checked⟩) (Block0465.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0466.catalog,TerminalIntegerCutBlock0466.rows,TerminalIntegerCutBlock0466.checked⟩) (Block0466.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0467.catalog,TerminalIntegerCutBlock0467.rows,TerminalIntegerCutBlock0467.checked⟩) (Block0467.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0468.catalog,TerminalIntegerCutBlock0468.rows,TerminalIntegerCutBlock0468.checked⟩) (Block0468.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0469.catalog,TerminalIntegerCutBlock0469.rows,TerminalIntegerCutBlock0469.checked⟩) (Block0469.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0470.catalog,TerminalIntegerCutBlock0470.rows,TerminalIntegerCutBlock0470.checked⟩) (Block0470.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0471.catalog,TerminalIntegerCutBlock0471.rows,TerminalIntegerCutBlock0471.checked⟩) (Block0471.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0472.catalog,TerminalIntegerCutBlock0472.rows,TerminalIntegerCutBlock0472.checked⟩) (Block0472.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0473.catalog,TerminalIntegerCutBlock0473.rows,TerminalIntegerCutBlock0473.checked⟩) (Block0473.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0474.catalog,TerminalIntegerCutBlock0474.rows,TerminalIntegerCutBlock0474.checked⟩) (Block0474.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0475.catalog,TerminalIntegerCutBlock0475.rows,TerminalIntegerCutBlock0475.checked⟩) (Block0475.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0476.catalog,TerminalIntegerCutBlock0476.rows,TerminalIntegerCutBlock0476.checked⟩) (Block0476.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0477.catalog,TerminalIntegerCutBlock0477.rows,TerminalIntegerCutBlock0477.checked⟩) (Block0477.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0478.catalog,TerminalIntegerCutBlock0478.rows,TerminalIntegerCutBlock0478.checked⟩) (Block0478.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0479.catalog,TerminalIntegerCutBlock0479.rows,TerminalIntegerCutBlock0479.checked⟩) (Block0479.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group29
