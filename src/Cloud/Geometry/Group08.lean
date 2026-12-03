import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0128
import Cloud.Geometry.Block0129
import Cloud.Geometry.Block0130
import Cloud.Geometry.Block0131
import Cloud.Geometry.Block0132
import Cloud.Geometry.Block0133
import Cloud.Geometry.Block0134
import Cloud.Geometry.Block0135
import Cloud.Geometry.Block0136
import Cloud.Geometry.Block0137
import Cloud.Geometry.Block0138
import Cloud.Geometry.Block0139
import Cloud.Geometry.Block0140
import Cloud.Geometry.Block0141
import Cloud.Geometry.Block0142
import Cloud.Geometry.Block0143
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group08
def group : List Block := [⟨TerminalIntegerCutBlock0128.catalog,TerminalIntegerCutBlock0128.rows,TerminalIntegerCutBlock0128.checked⟩,⟨TerminalIntegerCutBlock0129.catalog,TerminalIntegerCutBlock0129.rows,TerminalIntegerCutBlock0129.checked⟩,⟨TerminalIntegerCutBlock0130.catalog,TerminalIntegerCutBlock0130.rows,TerminalIntegerCutBlock0130.checked⟩,⟨TerminalIntegerCutBlock0131.catalog,TerminalIntegerCutBlock0131.rows,TerminalIntegerCutBlock0131.checked⟩,⟨TerminalIntegerCutBlock0132.catalog,TerminalIntegerCutBlock0132.rows,TerminalIntegerCutBlock0132.checked⟩,⟨TerminalIntegerCutBlock0133.catalog,TerminalIntegerCutBlock0133.rows,TerminalIntegerCutBlock0133.checked⟩,⟨TerminalIntegerCutBlock0134.catalog,TerminalIntegerCutBlock0134.rows,TerminalIntegerCutBlock0134.checked⟩,⟨TerminalIntegerCutBlock0135.catalog,TerminalIntegerCutBlock0135.rows,TerminalIntegerCutBlock0135.checked⟩,⟨TerminalIntegerCutBlock0136.catalog,TerminalIntegerCutBlock0136.rows,TerminalIntegerCutBlock0136.checked⟩,⟨TerminalIntegerCutBlock0137.catalog,TerminalIntegerCutBlock0137.rows,TerminalIntegerCutBlock0137.checked⟩,⟨TerminalIntegerCutBlock0138.catalog,TerminalIntegerCutBlock0138.rows,TerminalIntegerCutBlock0138.checked⟩,⟨TerminalIntegerCutBlock0139.catalog,TerminalIntegerCutBlock0139.rows,TerminalIntegerCutBlock0139.checked⟩,⟨TerminalIntegerCutBlock0140.catalog,TerminalIntegerCutBlock0140.rows,TerminalIntegerCutBlock0140.checked⟩,⟨TerminalIntegerCutBlock0141.catalog,TerminalIntegerCutBlock0141.rows,TerminalIntegerCutBlock0141.checked⟩,⟨TerminalIntegerCutBlock0142.catalog,TerminalIntegerCutBlock0142.rows,TerminalIntegerCutBlock0142.checked⟩,⟨TerminalIntegerCutBlock0143.catalog,TerminalIntegerCutBlock0143.rows,TerminalIntegerCutBlock0143.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0128.catalog,TerminalIntegerCutBlock0128.rows,TerminalIntegerCutBlock0128.checked⟩) (Block0128.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0129.catalog,TerminalIntegerCutBlock0129.rows,TerminalIntegerCutBlock0129.checked⟩) (Block0129.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0130.catalog,TerminalIntegerCutBlock0130.rows,TerminalIntegerCutBlock0130.checked⟩) (Block0130.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0131.catalog,TerminalIntegerCutBlock0131.rows,TerminalIntegerCutBlock0131.checked⟩) (Block0131.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0132.catalog,TerminalIntegerCutBlock0132.rows,TerminalIntegerCutBlock0132.checked⟩) (Block0132.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0133.catalog,TerminalIntegerCutBlock0133.rows,TerminalIntegerCutBlock0133.checked⟩) (Block0133.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0134.catalog,TerminalIntegerCutBlock0134.rows,TerminalIntegerCutBlock0134.checked⟩) (Block0134.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0135.catalog,TerminalIntegerCutBlock0135.rows,TerminalIntegerCutBlock0135.checked⟩) (Block0135.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0136.catalog,TerminalIntegerCutBlock0136.rows,TerminalIntegerCutBlock0136.checked⟩) (Block0136.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0137.catalog,TerminalIntegerCutBlock0137.rows,TerminalIntegerCutBlock0137.checked⟩) (Block0137.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0138.catalog,TerminalIntegerCutBlock0138.rows,TerminalIntegerCutBlock0138.checked⟩) (Block0138.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0139.catalog,TerminalIntegerCutBlock0139.rows,TerminalIntegerCutBlock0139.checked⟩) (Block0139.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0140.catalog,TerminalIntegerCutBlock0140.rows,TerminalIntegerCutBlock0140.checked⟩) (Block0140.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0141.catalog,TerminalIntegerCutBlock0141.rows,TerminalIntegerCutBlock0141.checked⟩) (Block0141.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0142.catalog,TerminalIntegerCutBlock0142.rows,TerminalIntegerCutBlock0142.checked⟩) (Block0142.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0143.catalog,TerminalIntegerCutBlock0143.rows,TerminalIntegerCutBlock0143.checked⟩) (Block0143.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group08
