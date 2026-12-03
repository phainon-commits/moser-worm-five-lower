import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0096
import Cloud.Geometry.Block0097
import Cloud.Geometry.Block0098
import Cloud.Geometry.Block0099
import Cloud.Geometry.Block0100
import Cloud.Geometry.Block0101
import Cloud.Geometry.Block0102
import Cloud.Geometry.Block0103
import Cloud.Geometry.Block0104
import Cloud.Geometry.Block0105
import Cloud.Geometry.Block0106
import Cloud.Geometry.Block0107
import Cloud.Geometry.Block0108
import Cloud.Geometry.Block0109
import Cloud.Geometry.Block0110
import Cloud.Geometry.Block0111
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group06
def group : List Block := [⟨TerminalIntegerCutBlock0096.catalog,TerminalIntegerCutBlock0096.rows,TerminalIntegerCutBlock0096.checked⟩,⟨TerminalIntegerCutBlock0097.catalog,TerminalIntegerCutBlock0097.rows,TerminalIntegerCutBlock0097.checked⟩,⟨TerminalIntegerCutBlock0098.catalog,TerminalIntegerCutBlock0098.rows,TerminalIntegerCutBlock0098.checked⟩,⟨TerminalIntegerCutBlock0099.catalog,TerminalIntegerCutBlock0099.rows,TerminalIntegerCutBlock0099.checked⟩,⟨TerminalIntegerCutBlock0100.catalog,TerminalIntegerCutBlock0100.rows,TerminalIntegerCutBlock0100.checked⟩,⟨TerminalIntegerCutBlock0101.catalog,TerminalIntegerCutBlock0101.rows,TerminalIntegerCutBlock0101.checked⟩,⟨TerminalIntegerCutBlock0102.catalog,TerminalIntegerCutBlock0102.rows,TerminalIntegerCutBlock0102.checked⟩,⟨TerminalIntegerCutBlock0103.catalog,TerminalIntegerCutBlock0103.rows,TerminalIntegerCutBlock0103.checked⟩,⟨TerminalIntegerCutBlock0104.catalog,TerminalIntegerCutBlock0104.rows,TerminalIntegerCutBlock0104.checked⟩,⟨TerminalIntegerCutBlock0105.catalog,TerminalIntegerCutBlock0105.rows,TerminalIntegerCutBlock0105.checked⟩,⟨TerminalIntegerCutBlock0106.catalog,TerminalIntegerCutBlock0106.rows,TerminalIntegerCutBlock0106.checked⟩,⟨TerminalIntegerCutBlock0107.catalog,TerminalIntegerCutBlock0107.rows,TerminalIntegerCutBlock0107.checked⟩,⟨TerminalIntegerCutBlock0108.catalog,TerminalIntegerCutBlock0108.rows,TerminalIntegerCutBlock0108.checked⟩,⟨TerminalIntegerCutBlock0109.catalog,TerminalIntegerCutBlock0109.rows,TerminalIntegerCutBlock0109.checked⟩,⟨TerminalIntegerCutBlock0110.catalog,TerminalIntegerCutBlock0110.rows,TerminalIntegerCutBlock0110.checked⟩,⟨TerminalIntegerCutBlock0111.catalog,TerminalIntegerCutBlock0111.rows,TerminalIntegerCutBlock0111.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0096.catalog,TerminalIntegerCutBlock0096.rows,TerminalIntegerCutBlock0096.checked⟩) (Block0096.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0097.catalog,TerminalIntegerCutBlock0097.rows,TerminalIntegerCutBlock0097.checked⟩) (Block0097.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0098.catalog,TerminalIntegerCutBlock0098.rows,TerminalIntegerCutBlock0098.checked⟩) (Block0098.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0099.catalog,TerminalIntegerCutBlock0099.rows,TerminalIntegerCutBlock0099.checked⟩) (Block0099.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0100.catalog,TerminalIntegerCutBlock0100.rows,TerminalIntegerCutBlock0100.checked⟩) (Block0100.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0101.catalog,TerminalIntegerCutBlock0101.rows,TerminalIntegerCutBlock0101.checked⟩) (Block0101.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0102.catalog,TerminalIntegerCutBlock0102.rows,TerminalIntegerCutBlock0102.checked⟩) (Block0102.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0103.catalog,TerminalIntegerCutBlock0103.rows,TerminalIntegerCutBlock0103.checked⟩) (Block0103.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0104.catalog,TerminalIntegerCutBlock0104.rows,TerminalIntegerCutBlock0104.checked⟩) (Block0104.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0105.catalog,TerminalIntegerCutBlock0105.rows,TerminalIntegerCutBlock0105.checked⟩) (Block0105.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0106.catalog,TerminalIntegerCutBlock0106.rows,TerminalIntegerCutBlock0106.checked⟩) (Block0106.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0107.catalog,TerminalIntegerCutBlock0107.rows,TerminalIntegerCutBlock0107.checked⟩) (Block0107.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0108.catalog,TerminalIntegerCutBlock0108.rows,TerminalIntegerCutBlock0108.checked⟩) (Block0108.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0109.catalog,TerminalIntegerCutBlock0109.rows,TerminalIntegerCutBlock0109.checked⟩) (Block0109.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0110.catalog,TerminalIntegerCutBlock0110.rows,TerminalIntegerCutBlock0110.checked⟩) (Block0110.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0111.catalog,TerminalIntegerCutBlock0111.rows,TerminalIntegerCutBlock0111.checked⟩) (Block0111.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group06
