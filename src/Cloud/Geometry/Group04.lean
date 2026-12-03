import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0064
import Cloud.Geometry.Block0065
import Cloud.Geometry.Block0066
import Cloud.Geometry.Block0067
import Cloud.Geometry.Block0068
import Cloud.Geometry.Block0069
import Cloud.Geometry.Block0070
import Cloud.Geometry.Block0071
import Cloud.Geometry.Block0072
import Cloud.Geometry.Block0073
import Cloud.Geometry.Block0074
import Cloud.Geometry.Block0075
import Cloud.Geometry.Block0076
import Cloud.Geometry.Block0077
import Cloud.Geometry.Block0078
import Cloud.Geometry.Block0079
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group04
def group : List Block := [⟨TerminalIntegerCutBlock0064.catalog,TerminalIntegerCutBlock0064.rows,TerminalIntegerCutBlock0064.checked⟩,⟨TerminalIntegerCutBlock0065.catalog,TerminalIntegerCutBlock0065.rows,TerminalIntegerCutBlock0065.checked⟩,⟨TerminalIntegerCutBlock0066.catalog,TerminalIntegerCutBlock0066.rows,TerminalIntegerCutBlock0066.checked⟩,⟨TerminalIntegerCutBlock0067.catalog,TerminalIntegerCutBlock0067.rows,TerminalIntegerCutBlock0067.checked⟩,⟨TerminalIntegerCutBlock0068.catalog,TerminalIntegerCutBlock0068.rows,TerminalIntegerCutBlock0068.checked⟩,⟨TerminalIntegerCutBlock0069.catalog,TerminalIntegerCutBlock0069.rows,TerminalIntegerCutBlock0069.checked⟩,⟨TerminalIntegerCutBlock0070.catalog,TerminalIntegerCutBlock0070.rows,TerminalIntegerCutBlock0070.checked⟩,⟨TerminalIntegerCutBlock0071.catalog,TerminalIntegerCutBlock0071.rows,TerminalIntegerCutBlock0071.checked⟩,⟨TerminalIntegerCutBlock0072.catalog,TerminalIntegerCutBlock0072.rows,TerminalIntegerCutBlock0072.checked⟩,⟨TerminalIntegerCutBlock0073.catalog,TerminalIntegerCutBlock0073.rows,TerminalIntegerCutBlock0073.checked⟩,⟨TerminalIntegerCutBlock0074.catalog,TerminalIntegerCutBlock0074.rows,TerminalIntegerCutBlock0074.checked⟩,⟨TerminalIntegerCutBlock0075.catalog,TerminalIntegerCutBlock0075.rows,TerminalIntegerCutBlock0075.checked⟩,⟨TerminalIntegerCutBlock0076.catalog,TerminalIntegerCutBlock0076.rows,TerminalIntegerCutBlock0076.checked⟩,⟨TerminalIntegerCutBlock0077.catalog,TerminalIntegerCutBlock0077.rows,TerminalIntegerCutBlock0077.checked⟩,⟨TerminalIntegerCutBlock0078.catalog,TerminalIntegerCutBlock0078.rows,TerminalIntegerCutBlock0078.checked⟩,⟨TerminalIntegerCutBlock0079.catalog,TerminalIntegerCutBlock0079.rows,TerminalIntegerCutBlock0079.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0064.catalog,TerminalIntegerCutBlock0064.rows,TerminalIntegerCutBlock0064.checked⟩) (Block0064.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0065.catalog,TerminalIntegerCutBlock0065.rows,TerminalIntegerCutBlock0065.checked⟩) (Block0065.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0066.catalog,TerminalIntegerCutBlock0066.rows,TerminalIntegerCutBlock0066.checked⟩) (Block0066.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0067.catalog,TerminalIntegerCutBlock0067.rows,TerminalIntegerCutBlock0067.checked⟩) (Block0067.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0068.catalog,TerminalIntegerCutBlock0068.rows,TerminalIntegerCutBlock0068.checked⟩) (Block0068.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0069.catalog,TerminalIntegerCutBlock0069.rows,TerminalIntegerCutBlock0069.checked⟩) (Block0069.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0070.catalog,TerminalIntegerCutBlock0070.rows,TerminalIntegerCutBlock0070.checked⟩) (Block0070.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0071.catalog,TerminalIntegerCutBlock0071.rows,TerminalIntegerCutBlock0071.checked⟩) (Block0071.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0072.catalog,TerminalIntegerCutBlock0072.rows,TerminalIntegerCutBlock0072.checked⟩) (Block0072.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0073.catalog,TerminalIntegerCutBlock0073.rows,TerminalIntegerCutBlock0073.checked⟩) (Block0073.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0074.catalog,TerminalIntegerCutBlock0074.rows,TerminalIntegerCutBlock0074.checked⟩) (Block0074.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0075.catalog,TerminalIntegerCutBlock0075.rows,TerminalIntegerCutBlock0075.checked⟩) (Block0075.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0076.catalog,TerminalIntegerCutBlock0076.rows,TerminalIntegerCutBlock0076.checked⟩) (Block0076.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0077.catalog,TerminalIntegerCutBlock0077.rows,TerminalIntegerCutBlock0077.checked⟩) (Block0077.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0078.catalog,TerminalIntegerCutBlock0078.rows,TerminalIntegerCutBlock0078.checked⟩) (Block0078.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0079.catalog,TerminalIntegerCutBlock0079.rows,TerminalIntegerCutBlock0079.checked⟩) (Block0079.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group04
