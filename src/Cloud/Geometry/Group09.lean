import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0144
import Cloud.Geometry.Block0145
import Cloud.Geometry.Block0146
import Cloud.Geometry.Block0147
import Cloud.Geometry.Block0148
import Cloud.Geometry.Block0149
import Cloud.Geometry.Block0150
import Cloud.Geometry.Block0151
import Cloud.Geometry.Block0152
import Cloud.Geometry.Block0153
import Cloud.Geometry.Block0154
import Cloud.Geometry.Block0155
import Cloud.Geometry.Block0156
import Cloud.Geometry.Block0157
import Cloud.Geometry.Block0158
import Cloud.Geometry.Block0159
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group09
def group : List Block := [⟨TerminalIntegerCutBlock0144.catalog,TerminalIntegerCutBlock0144.rows,TerminalIntegerCutBlock0144.checked⟩,⟨TerminalIntegerCutBlock0145.catalog,TerminalIntegerCutBlock0145.rows,TerminalIntegerCutBlock0145.checked⟩,⟨TerminalIntegerCutBlock0146.catalog,TerminalIntegerCutBlock0146.rows,TerminalIntegerCutBlock0146.checked⟩,⟨TerminalIntegerCutBlock0147.catalog,TerminalIntegerCutBlock0147.rows,TerminalIntegerCutBlock0147.checked⟩,⟨TerminalIntegerCutBlock0148.catalog,TerminalIntegerCutBlock0148.rows,TerminalIntegerCutBlock0148.checked⟩,⟨TerminalIntegerCutBlock0149.catalog,TerminalIntegerCutBlock0149.rows,TerminalIntegerCutBlock0149.checked⟩,⟨TerminalIntegerCutBlock0150.catalog,TerminalIntegerCutBlock0150.rows,TerminalIntegerCutBlock0150.checked⟩,⟨TerminalIntegerCutBlock0151.catalog,TerminalIntegerCutBlock0151.rows,TerminalIntegerCutBlock0151.checked⟩,⟨TerminalIntegerCutBlock0152.catalog,TerminalIntegerCutBlock0152.rows,TerminalIntegerCutBlock0152.checked⟩,⟨TerminalIntegerCutBlock0153.catalog,TerminalIntegerCutBlock0153.rows,TerminalIntegerCutBlock0153.checked⟩,⟨TerminalIntegerCutBlock0154.catalog,TerminalIntegerCutBlock0154.rows,TerminalIntegerCutBlock0154.checked⟩,⟨TerminalIntegerCutBlock0155.catalog,TerminalIntegerCutBlock0155.rows,TerminalIntegerCutBlock0155.checked⟩,⟨TerminalIntegerCutBlock0156.catalog,TerminalIntegerCutBlock0156.rows,TerminalIntegerCutBlock0156.checked⟩,⟨TerminalIntegerCutBlock0157.catalog,TerminalIntegerCutBlock0157.rows,TerminalIntegerCutBlock0157.checked⟩,⟨TerminalIntegerCutBlock0158.catalog,TerminalIntegerCutBlock0158.rows,TerminalIntegerCutBlock0158.checked⟩,⟨TerminalIntegerCutBlock0159.catalog,TerminalIntegerCutBlock0159.rows,TerminalIntegerCutBlock0159.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0144.catalog,TerminalIntegerCutBlock0144.rows,TerminalIntegerCutBlock0144.checked⟩) (Block0144.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0145.catalog,TerminalIntegerCutBlock0145.rows,TerminalIntegerCutBlock0145.checked⟩) (Block0145.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0146.catalog,TerminalIntegerCutBlock0146.rows,TerminalIntegerCutBlock0146.checked⟩) (Block0146.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0147.catalog,TerminalIntegerCutBlock0147.rows,TerminalIntegerCutBlock0147.checked⟩) (Block0147.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0148.catalog,TerminalIntegerCutBlock0148.rows,TerminalIntegerCutBlock0148.checked⟩) (Block0148.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0149.catalog,TerminalIntegerCutBlock0149.rows,TerminalIntegerCutBlock0149.checked⟩) (Block0149.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0150.catalog,TerminalIntegerCutBlock0150.rows,TerminalIntegerCutBlock0150.checked⟩) (Block0150.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0151.catalog,TerminalIntegerCutBlock0151.rows,TerminalIntegerCutBlock0151.checked⟩) (Block0151.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0152.catalog,TerminalIntegerCutBlock0152.rows,TerminalIntegerCutBlock0152.checked⟩) (Block0152.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0153.catalog,TerminalIntegerCutBlock0153.rows,TerminalIntegerCutBlock0153.checked⟩) (Block0153.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0154.catalog,TerminalIntegerCutBlock0154.rows,TerminalIntegerCutBlock0154.checked⟩) (Block0154.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0155.catalog,TerminalIntegerCutBlock0155.rows,TerminalIntegerCutBlock0155.checked⟩) (Block0155.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0156.catalog,TerminalIntegerCutBlock0156.rows,TerminalIntegerCutBlock0156.checked⟩) (Block0156.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0157.catalog,TerminalIntegerCutBlock0157.rows,TerminalIntegerCutBlock0157.checked⟩) (Block0157.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0158.catalog,TerminalIntegerCutBlock0158.rows,TerminalIntegerCutBlock0158.checked⟩) (Block0158.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0159.catalog,TerminalIntegerCutBlock0159.rows,TerminalIntegerCutBlock0159.checked⟩) (Block0159.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group09
