import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0224
import Cloud.Geometry.Block0225
import Cloud.Geometry.Block0226
import Cloud.Geometry.Block0227
import Cloud.Geometry.Block0228
import Cloud.Geometry.Block0229
import Cloud.Geometry.Block0230
import Cloud.Geometry.Block0231
import Cloud.Geometry.Block0232
import Cloud.Geometry.Block0233
import Cloud.Geometry.Block0234
import Cloud.Geometry.Block0235
import Cloud.Geometry.Block0236
import Cloud.Geometry.Block0237
import Cloud.Geometry.Block0238
import Cloud.Geometry.Block0239
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group14
def group : List Block := [⟨TerminalIntegerCutBlock0224.catalog,TerminalIntegerCutBlock0224.rows,TerminalIntegerCutBlock0224.checked⟩,⟨TerminalIntegerCutBlock0225.catalog,TerminalIntegerCutBlock0225.rows,TerminalIntegerCutBlock0225.checked⟩,⟨TerminalIntegerCutBlock0226.catalog,TerminalIntegerCutBlock0226.rows,TerminalIntegerCutBlock0226.checked⟩,⟨TerminalIntegerCutBlock0227.catalog,TerminalIntegerCutBlock0227.rows,TerminalIntegerCutBlock0227.checked⟩,⟨TerminalIntegerCutBlock0228.catalog,TerminalIntegerCutBlock0228.rows,TerminalIntegerCutBlock0228.checked⟩,⟨TerminalIntegerCutBlock0229.catalog,TerminalIntegerCutBlock0229.rows,TerminalIntegerCutBlock0229.checked⟩,⟨TerminalIntegerCutBlock0230.catalog,TerminalIntegerCutBlock0230.rows,TerminalIntegerCutBlock0230.checked⟩,⟨TerminalIntegerCutBlock0231.catalog,TerminalIntegerCutBlock0231.rows,TerminalIntegerCutBlock0231.checked⟩,⟨TerminalIntegerCutBlock0232.catalog,TerminalIntegerCutBlock0232.rows,TerminalIntegerCutBlock0232.checked⟩,⟨TerminalIntegerCutBlock0233.catalog,TerminalIntegerCutBlock0233.rows,TerminalIntegerCutBlock0233.checked⟩,⟨TerminalIntegerCutBlock0234.catalog,TerminalIntegerCutBlock0234.rows,TerminalIntegerCutBlock0234.checked⟩,⟨TerminalIntegerCutBlock0235.catalog,TerminalIntegerCutBlock0235.rows,TerminalIntegerCutBlock0235.checked⟩,⟨TerminalIntegerCutBlock0236.catalog,TerminalIntegerCutBlock0236.rows,TerminalIntegerCutBlock0236.checked⟩,⟨TerminalIntegerCutBlock0237.catalog,TerminalIntegerCutBlock0237.rows,TerminalIntegerCutBlock0237.checked⟩,⟨TerminalIntegerCutBlock0238.catalog,TerminalIntegerCutBlock0238.rows,TerminalIntegerCutBlock0238.checked⟩,⟨TerminalIntegerCutBlock0239.catalog,TerminalIntegerCutBlock0239.rows,TerminalIntegerCutBlock0239.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0224.catalog,TerminalIntegerCutBlock0224.rows,TerminalIntegerCutBlock0224.checked⟩) (Block0224.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0225.catalog,TerminalIntegerCutBlock0225.rows,TerminalIntegerCutBlock0225.checked⟩) (Block0225.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0226.catalog,TerminalIntegerCutBlock0226.rows,TerminalIntegerCutBlock0226.checked⟩) (Block0226.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0227.catalog,TerminalIntegerCutBlock0227.rows,TerminalIntegerCutBlock0227.checked⟩) (Block0227.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0228.catalog,TerminalIntegerCutBlock0228.rows,TerminalIntegerCutBlock0228.checked⟩) (Block0228.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0229.catalog,TerminalIntegerCutBlock0229.rows,TerminalIntegerCutBlock0229.checked⟩) (Block0229.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0230.catalog,TerminalIntegerCutBlock0230.rows,TerminalIntegerCutBlock0230.checked⟩) (Block0230.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0231.catalog,TerminalIntegerCutBlock0231.rows,TerminalIntegerCutBlock0231.checked⟩) (Block0231.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0232.catalog,TerminalIntegerCutBlock0232.rows,TerminalIntegerCutBlock0232.checked⟩) (Block0232.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0233.catalog,TerminalIntegerCutBlock0233.rows,TerminalIntegerCutBlock0233.checked⟩) (Block0233.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0234.catalog,TerminalIntegerCutBlock0234.rows,TerminalIntegerCutBlock0234.checked⟩) (Block0234.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0235.catalog,TerminalIntegerCutBlock0235.rows,TerminalIntegerCutBlock0235.checked⟩) (Block0235.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0236.catalog,TerminalIntegerCutBlock0236.rows,TerminalIntegerCutBlock0236.checked⟩) (Block0236.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0237.catalog,TerminalIntegerCutBlock0237.rows,TerminalIntegerCutBlock0237.checked⟩) (Block0237.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0238.catalog,TerminalIntegerCutBlock0238.rows,TerminalIntegerCutBlock0238.checked⟩) (Block0238.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0239.catalog,TerminalIntegerCutBlock0239.rows,TerminalIntegerCutBlock0239.checked⟩) (Block0239.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group14
