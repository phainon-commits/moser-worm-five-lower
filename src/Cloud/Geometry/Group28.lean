import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0448
import Cloud.Geometry.Block0449
import Cloud.Geometry.Block0450
import Cloud.Geometry.Block0451
import Cloud.Geometry.Block0452
import Cloud.Geometry.Block0453
import Cloud.Geometry.Block0454
import Cloud.Geometry.Block0455
import Cloud.Geometry.Block0456
import Cloud.Geometry.Block0457
import Cloud.Geometry.Block0458
import Cloud.Geometry.Block0459
import Cloud.Geometry.Block0460
import Cloud.Geometry.Block0461
import Cloud.Geometry.Block0462
import Cloud.Geometry.Block0463
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group28
def group : List Block := [⟨TerminalIntegerCutBlock0448.catalog,TerminalIntegerCutBlock0448.rows,TerminalIntegerCutBlock0448.checked⟩,⟨TerminalIntegerCutBlock0449.catalog,TerminalIntegerCutBlock0449.rows,TerminalIntegerCutBlock0449.checked⟩,⟨TerminalIntegerCutBlock0450.catalog,TerminalIntegerCutBlock0450.rows,TerminalIntegerCutBlock0450.checked⟩,⟨TerminalIntegerCutBlock0451.catalog,TerminalIntegerCutBlock0451.rows,TerminalIntegerCutBlock0451.checked⟩,⟨TerminalIntegerCutBlock0452.catalog,TerminalIntegerCutBlock0452.rows,TerminalIntegerCutBlock0452.checked⟩,⟨TerminalIntegerCutBlock0453.catalog,TerminalIntegerCutBlock0453.rows,TerminalIntegerCutBlock0453.checked⟩,⟨TerminalIntegerCutBlock0454.catalog,TerminalIntegerCutBlock0454.rows,TerminalIntegerCutBlock0454.checked⟩,⟨TerminalIntegerCutBlock0455.catalog,TerminalIntegerCutBlock0455.rows,TerminalIntegerCutBlock0455.checked⟩,⟨TerminalIntegerCutBlock0456.catalog,TerminalIntegerCutBlock0456.rows,TerminalIntegerCutBlock0456.checked⟩,⟨TerminalIntegerCutBlock0457.catalog,TerminalIntegerCutBlock0457.rows,TerminalIntegerCutBlock0457.checked⟩,⟨TerminalIntegerCutBlock0458.catalog,TerminalIntegerCutBlock0458.rows,TerminalIntegerCutBlock0458.checked⟩,⟨TerminalIntegerCutBlock0459.catalog,TerminalIntegerCutBlock0459.rows,TerminalIntegerCutBlock0459.checked⟩,⟨TerminalIntegerCutBlock0460.catalog,TerminalIntegerCutBlock0460.rows,TerminalIntegerCutBlock0460.checked⟩,⟨TerminalIntegerCutBlock0461.catalog,TerminalIntegerCutBlock0461.rows,TerminalIntegerCutBlock0461.checked⟩,⟨TerminalIntegerCutBlock0462.catalog,TerminalIntegerCutBlock0462.rows,TerminalIntegerCutBlock0462.checked⟩,⟨TerminalIntegerCutBlock0463.catalog,TerminalIntegerCutBlock0463.rows,TerminalIntegerCutBlock0463.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0448.catalog,TerminalIntegerCutBlock0448.rows,TerminalIntegerCutBlock0448.checked⟩) (Block0448.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0449.catalog,TerminalIntegerCutBlock0449.rows,TerminalIntegerCutBlock0449.checked⟩) (Block0449.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0450.catalog,TerminalIntegerCutBlock0450.rows,TerminalIntegerCutBlock0450.checked⟩) (Block0450.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0451.catalog,TerminalIntegerCutBlock0451.rows,TerminalIntegerCutBlock0451.checked⟩) (Block0451.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0452.catalog,TerminalIntegerCutBlock0452.rows,TerminalIntegerCutBlock0452.checked⟩) (Block0452.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0453.catalog,TerminalIntegerCutBlock0453.rows,TerminalIntegerCutBlock0453.checked⟩) (Block0453.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0454.catalog,TerminalIntegerCutBlock0454.rows,TerminalIntegerCutBlock0454.checked⟩) (Block0454.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0455.catalog,TerminalIntegerCutBlock0455.rows,TerminalIntegerCutBlock0455.checked⟩) (Block0455.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0456.catalog,TerminalIntegerCutBlock0456.rows,TerminalIntegerCutBlock0456.checked⟩) (Block0456.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0457.catalog,TerminalIntegerCutBlock0457.rows,TerminalIntegerCutBlock0457.checked⟩) (Block0457.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0458.catalog,TerminalIntegerCutBlock0458.rows,TerminalIntegerCutBlock0458.checked⟩) (Block0458.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0459.catalog,TerminalIntegerCutBlock0459.rows,TerminalIntegerCutBlock0459.checked⟩) (Block0459.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0460.catalog,TerminalIntegerCutBlock0460.rows,TerminalIntegerCutBlock0460.checked⟩) (Block0460.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0461.catalog,TerminalIntegerCutBlock0461.rows,TerminalIntegerCutBlock0461.checked⟩) (Block0461.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0462.catalog,TerminalIntegerCutBlock0462.rows,TerminalIntegerCutBlock0462.checked⟩) (Block0462.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0463.catalog,TerminalIntegerCutBlock0463.rows,TerminalIntegerCutBlock0463.checked⟩) (Block0463.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group28
