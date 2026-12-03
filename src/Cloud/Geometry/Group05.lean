import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0080
import Cloud.Geometry.Block0081
import Cloud.Geometry.Block0082
import Cloud.Geometry.Block0083
import Cloud.Geometry.Block0084
import Cloud.Geometry.Block0085
import Cloud.Geometry.Block0086
import Cloud.Geometry.Block0087
import Cloud.Geometry.Block0088
import Cloud.Geometry.Block0089
import Cloud.Geometry.Block0090
import Cloud.Geometry.Block0091
import Cloud.Geometry.Block0092
import Cloud.Geometry.Block0093
import Cloud.Geometry.Block0094
import Cloud.Geometry.Block0095
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group05
def group : List Block := [⟨TerminalIntegerCutBlock0080.catalog,TerminalIntegerCutBlock0080.rows,TerminalIntegerCutBlock0080.checked⟩,⟨TerminalIntegerCutBlock0081.catalog,TerminalIntegerCutBlock0081.rows,TerminalIntegerCutBlock0081.checked⟩,⟨TerminalIntegerCutBlock0082.catalog,TerminalIntegerCutBlock0082.rows,TerminalIntegerCutBlock0082.checked⟩,⟨TerminalIntegerCutBlock0083.catalog,TerminalIntegerCutBlock0083.rows,TerminalIntegerCutBlock0083.checked⟩,⟨TerminalIntegerCutBlock0084.catalog,TerminalIntegerCutBlock0084.rows,TerminalIntegerCutBlock0084.checked⟩,⟨TerminalIntegerCutBlock0085.catalog,TerminalIntegerCutBlock0085.rows,TerminalIntegerCutBlock0085.checked⟩,⟨TerminalIntegerCutBlock0086.catalog,TerminalIntegerCutBlock0086.rows,TerminalIntegerCutBlock0086.checked⟩,⟨TerminalIntegerCutBlock0087.catalog,TerminalIntegerCutBlock0087.rows,TerminalIntegerCutBlock0087.checked⟩,⟨TerminalIntegerCutBlock0088.catalog,TerminalIntegerCutBlock0088.rows,TerminalIntegerCutBlock0088.checked⟩,⟨TerminalIntegerCutBlock0089.catalog,TerminalIntegerCutBlock0089.rows,TerminalIntegerCutBlock0089.checked⟩,⟨TerminalIntegerCutBlock0090.catalog,TerminalIntegerCutBlock0090.rows,TerminalIntegerCutBlock0090.checked⟩,⟨TerminalIntegerCutBlock0091.catalog,TerminalIntegerCutBlock0091.rows,TerminalIntegerCutBlock0091.checked⟩,⟨TerminalIntegerCutBlock0092.catalog,TerminalIntegerCutBlock0092.rows,TerminalIntegerCutBlock0092.checked⟩,⟨TerminalIntegerCutBlock0093.catalog,TerminalIntegerCutBlock0093.rows,TerminalIntegerCutBlock0093.checked⟩,⟨TerminalIntegerCutBlock0094.catalog,TerminalIntegerCutBlock0094.rows,TerminalIntegerCutBlock0094.checked⟩,⟨TerminalIntegerCutBlock0095.catalog,TerminalIntegerCutBlock0095.rows,TerminalIntegerCutBlock0095.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0080.catalog,TerminalIntegerCutBlock0080.rows,TerminalIntegerCutBlock0080.checked⟩) (Block0080.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0081.catalog,TerminalIntegerCutBlock0081.rows,TerminalIntegerCutBlock0081.checked⟩) (Block0081.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0082.catalog,TerminalIntegerCutBlock0082.rows,TerminalIntegerCutBlock0082.checked⟩) (Block0082.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0083.catalog,TerminalIntegerCutBlock0083.rows,TerminalIntegerCutBlock0083.checked⟩) (Block0083.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0084.catalog,TerminalIntegerCutBlock0084.rows,TerminalIntegerCutBlock0084.checked⟩) (Block0084.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0085.catalog,TerminalIntegerCutBlock0085.rows,TerminalIntegerCutBlock0085.checked⟩) (Block0085.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0086.catalog,TerminalIntegerCutBlock0086.rows,TerminalIntegerCutBlock0086.checked⟩) (Block0086.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0087.catalog,TerminalIntegerCutBlock0087.rows,TerminalIntegerCutBlock0087.checked⟩) (Block0087.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0088.catalog,TerminalIntegerCutBlock0088.rows,TerminalIntegerCutBlock0088.checked⟩) (Block0088.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0089.catalog,TerminalIntegerCutBlock0089.rows,TerminalIntegerCutBlock0089.checked⟩) (Block0089.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0090.catalog,TerminalIntegerCutBlock0090.rows,TerminalIntegerCutBlock0090.checked⟩) (Block0090.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0091.catalog,TerminalIntegerCutBlock0091.rows,TerminalIntegerCutBlock0091.checked⟩) (Block0091.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0092.catalog,TerminalIntegerCutBlock0092.rows,TerminalIntegerCutBlock0092.checked⟩) (Block0092.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0093.catalog,TerminalIntegerCutBlock0093.rows,TerminalIntegerCutBlock0093.checked⟩) (Block0093.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0094.catalog,TerminalIntegerCutBlock0094.rows,TerminalIntegerCutBlock0094.checked⟩) (Block0094.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0095.catalog,TerminalIntegerCutBlock0095.rows,TerminalIntegerCutBlock0095.checked⟩) (Block0095.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group05
