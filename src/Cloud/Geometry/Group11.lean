import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0176
import Cloud.Geometry.Block0177
import Cloud.Geometry.Block0178
import Cloud.Geometry.Block0179
import Cloud.Geometry.Block0180
import Cloud.Geometry.Block0181
import Cloud.Geometry.Block0182
import Cloud.Geometry.Block0183
import Cloud.Geometry.Block0184
import Cloud.Geometry.Block0185
import Cloud.Geometry.Block0186
import Cloud.Geometry.Block0187
import Cloud.Geometry.Block0188
import Cloud.Geometry.Block0189
import Cloud.Geometry.Block0190
import Cloud.Geometry.Block0191
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group11
def group : List Block := [⟨TerminalIntegerCutBlock0176.catalog,TerminalIntegerCutBlock0176.rows,TerminalIntegerCutBlock0176.checked⟩,⟨TerminalIntegerCutBlock0177.catalog,TerminalIntegerCutBlock0177.rows,TerminalIntegerCutBlock0177.checked⟩,⟨TerminalIntegerCutBlock0178.catalog,TerminalIntegerCutBlock0178.rows,TerminalIntegerCutBlock0178.checked⟩,⟨TerminalIntegerCutBlock0179.catalog,TerminalIntegerCutBlock0179.rows,TerminalIntegerCutBlock0179.checked⟩,⟨TerminalIntegerCutBlock0180.catalog,TerminalIntegerCutBlock0180.rows,TerminalIntegerCutBlock0180.checked⟩,⟨TerminalIntegerCutBlock0181.catalog,TerminalIntegerCutBlock0181.rows,TerminalIntegerCutBlock0181.checked⟩,⟨TerminalIntegerCutBlock0182.catalog,TerminalIntegerCutBlock0182.rows,TerminalIntegerCutBlock0182.checked⟩,⟨TerminalIntegerCutBlock0183.catalog,TerminalIntegerCutBlock0183.rows,TerminalIntegerCutBlock0183.checked⟩,⟨TerminalIntegerCutBlock0184.catalog,TerminalIntegerCutBlock0184.rows,TerminalIntegerCutBlock0184.checked⟩,⟨TerminalIntegerCutBlock0185.catalog,TerminalIntegerCutBlock0185.rows,TerminalIntegerCutBlock0185.checked⟩,⟨TerminalIntegerCutBlock0186.catalog,TerminalIntegerCutBlock0186.rows,TerminalIntegerCutBlock0186.checked⟩,⟨TerminalIntegerCutBlock0187.catalog,TerminalIntegerCutBlock0187.rows,TerminalIntegerCutBlock0187.checked⟩,⟨TerminalIntegerCutBlock0188.catalog,TerminalIntegerCutBlock0188.rows,TerminalIntegerCutBlock0188.checked⟩,⟨TerminalIntegerCutBlock0189.catalog,TerminalIntegerCutBlock0189.rows,TerminalIntegerCutBlock0189.checked⟩,⟨TerminalIntegerCutBlock0190.catalog,TerminalIntegerCutBlock0190.rows,TerminalIntegerCutBlock0190.checked⟩,⟨TerminalIntegerCutBlock0191.catalog,TerminalIntegerCutBlock0191.rows,TerminalIntegerCutBlock0191.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0176.catalog,TerminalIntegerCutBlock0176.rows,TerminalIntegerCutBlock0176.checked⟩) (Block0176.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0177.catalog,TerminalIntegerCutBlock0177.rows,TerminalIntegerCutBlock0177.checked⟩) (Block0177.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0178.catalog,TerminalIntegerCutBlock0178.rows,TerminalIntegerCutBlock0178.checked⟩) (Block0178.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0179.catalog,TerminalIntegerCutBlock0179.rows,TerminalIntegerCutBlock0179.checked⟩) (Block0179.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0180.catalog,TerminalIntegerCutBlock0180.rows,TerminalIntegerCutBlock0180.checked⟩) (Block0180.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0181.catalog,TerminalIntegerCutBlock0181.rows,TerminalIntegerCutBlock0181.checked⟩) (Block0181.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0182.catalog,TerminalIntegerCutBlock0182.rows,TerminalIntegerCutBlock0182.checked⟩) (Block0182.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0183.catalog,TerminalIntegerCutBlock0183.rows,TerminalIntegerCutBlock0183.checked⟩) (Block0183.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0184.catalog,TerminalIntegerCutBlock0184.rows,TerminalIntegerCutBlock0184.checked⟩) (Block0184.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0185.catalog,TerminalIntegerCutBlock0185.rows,TerminalIntegerCutBlock0185.checked⟩) (Block0185.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0186.catalog,TerminalIntegerCutBlock0186.rows,TerminalIntegerCutBlock0186.checked⟩) (Block0186.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0187.catalog,TerminalIntegerCutBlock0187.rows,TerminalIntegerCutBlock0187.checked⟩) (Block0187.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0188.catalog,TerminalIntegerCutBlock0188.rows,TerminalIntegerCutBlock0188.checked⟩) (Block0188.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0189.catalog,TerminalIntegerCutBlock0189.rows,TerminalIntegerCutBlock0189.checked⟩) (Block0189.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0190.catalog,TerminalIntegerCutBlock0190.rows,TerminalIntegerCutBlock0190.checked⟩) (Block0190.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0191.catalog,TerminalIntegerCutBlock0191.rows,TerminalIntegerCutBlock0191.checked⟩) (Block0191.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group11
