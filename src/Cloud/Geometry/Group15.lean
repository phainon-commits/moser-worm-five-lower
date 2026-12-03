import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0240
import Cloud.Geometry.Block0241
import Cloud.Geometry.Block0242
import Cloud.Geometry.Block0243
import Cloud.Geometry.Block0244
import Cloud.Geometry.Block0245
import Cloud.Geometry.Block0246
import Cloud.Geometry.Block0247
import Cloud.Geometry.Block0248
import Cloud.Geometry.Block0249
import Cloud.Geometry.Block0250
import Cloud.Geometry.Block0251
import Cloud.Geometry.Block0252
import Cloud.Geometry.Block0253
import Cloud.Geometry.Block0254
import Cloud.Geometry.Block0255
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group15
def group : List Block := [⟨TerminalIntegerCutBlock0240.catalog,TerminalIntegerCutBlock0240.rows,TerminalIntegerCutBlock0240.checked⟩,⟨TerminalIntegerCutBlock0241.catalog,TerminalIntegerCutBlock0241.rows,TerminalIntegerCutBlock0241.checked⟩,⟨TerminalIntegerCutBlock0242.catalog,TerminalIntegerCutBlock0242.rows,TerminalIntegerCutBlock0242.checked⟩,⟨TerminalIntegerCutBlock0243.catalog,TerminalIntegerCutBlock0243.rows,TerminalIntegerCutBlock0243.checked⟩,⟨TerminalIntegerCutBlock0244.catalog,TerminalIntegerCutBlock0244.rows,TerminalIntegerCutBlock0244.checked⟩,⟨TerminalIntegerCutBlock0245.catalog,TerminalIntegerCutBlock0245.rows,TerminalIntegerCutBlock0245.checked⟩,⟨TerminalIntegerCutBlock0246.catalog,TerminalIntegerCutBlock0246.rows,TerminalIntegerCutBlock0246.checked⟩,⟨TerminalIntegerCutBlock0247.catalog,TerminalIntegerCutBlock0247.rows,TerminalIntegerCutBlock0247.checked⟩,⟨TerminalIntegerCutBlock0248.catalog,TerminalIntegerCutBlock0248.rows,TerminalIntegerCutBlock0248.checked⟩,⟨TerminalIntegerCutBlock0249.catalog,TerminalIntegerCutBlock0249.rows,TerminalIntegerCutBlock0249.checked⟩,⟨TerminalIntegerCutBlock0250.catalog,TerminalIntegerCutBlock0250.rows,TerminalIntegerCutBlock0250.checked⟩,⟨TerminalIntegerCutBlock0251.catalog,TerminalIntegerCutBlock0251.rows,TerminalIntegerCutBlock0251.checked⟩,⟨TerminalIntegerCutBlock0252.catalog,TerminalIntegerCutBlock0252.rows,TerminalIntegerCutBlock0252.checked⟩,⟨TerminalIntegerCutBlock0253.catalog,TerminalIntegerCutBlock0253.rows,TerminalIntegerCutBlock0253.checked⟩,⟨TerminalIntegerCutBlock0254.catalog,TerminalIntegerCutBlock0254.rows,TerminalIntegerCutBlock0254.checked⟩,⟨TerminalIntegerCutBlock0255.catalog,TerminalIntegerCutBlock0255.rows,TerminalIntegerCutBlock0255.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0240.catalog,TerminalIntegerCutBlock0240.rows,TerminalIntegerCutBlock0240.checked⟩) (Block0240.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0241.catalog,TerminalIntegerCutBlock0241.rows,TerminalIntegerCutBlock0241.checked⟩) (Block0241.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0242.catalog,TerminalIntegerCutBlock0242.rows,TerminalIntegerCutBlock0242.checked⟩) (Block0242.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0243.catalog,TerminalIntegerCutBlock0243.rows,TerminalIntegerCutBlock0243.checked⟩) (Block0243.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0244.catalog,TerminalIntegerCutBlock0244.rows,TerminalIntegerCutBlock0244.checked⟩) (Block0244.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0245.catalog,TerminalIntegerCutBlock0245.rows,TerminalIntegerCutBlock0245.checked⟩) (Block0245.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0246.catalog,TerminalIntegerCutBlock0246.rows,TerminalIntegerCutBlock0246.checked⟩) (Block0246.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0247.catalog,TerminalIntegerCutBlock0247.rows,TerminalIntegerCutBlock0247.checked⟩) (Block0247.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0248.catalog,TerminalIntegerCutBlock0248.rows,TerminalIntegerCutBlock0248.checked⟩) (Block0248.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0249.catalog,TerminalIntegerCutBlock0249.rows,TerminalIntegerCutBlock0249.checked⟩) (Block0249.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0250.catalog,TerminalIntegerCutBlock0250.rows,TerminalIntegerCutBlock0250.checked⟩) (Block0250.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0251.catalog,TerminalIntegerCutBlock0251.rows,TerminalIntegerCutBlock0251.checked⟩) (Block0251.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0252.catalog,TerminalIntegerCutBlock0252.rows,TerminalIntegerCutBlock0252.checked⟩) (Block0252.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0253.catalog,TerminalIntegerCutBlock0253.rows,TerminalIntegerCutBlock0253.checked⟩) (Block0253.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0254.catalog,TerminalIntegerCutBlock0254.rows,TerminalIntegerCutBlock0254.checked⟩) (Block0254.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0255.catalog,TerminalIntegerCutBlock0255.rows,TerminalIntegerCutBlock0255.checked⟩) (Block0255.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group15
