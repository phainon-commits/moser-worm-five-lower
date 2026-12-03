import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0208
import Cloud.Geometry.Block0209
import Cloud.Geometry.Block0210
import Cloud.Geometry.Block0211
import Cloud.Geometry.Block0212
import Cloud.Geometry.Block0213
import Cloud.Geometry.Block0214
import Cloud.Geometry.Block0215
import Cloud.Geometry.Block0216
import Cloud.Geometry.Block0217
import Cloud.Geometry.Block0218
import Cloud.Geometry.Block0219
import Cloud.Geometry.Block0220
import Cloud.Geometry.Block0221
import Cloud.Geometry.Block0222
import Cloud.Geometry.Block0223
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group13
def group : List Block := [⟨TerminalIntegerCutBlock0208.catalog,TerminalIntegerCutBlock0208.rows,TerminalIntegerCutBlock0208.checked⟩,⟨TerminalIntegerCutBlock0209.catalog,TerminalIntegerCutBlock0209.rows,TerminalIntegerCutBlock0209.checked⟩,⟨TerminalIntegerCutBlock0210.catalog,TerminalIntegerCutBlock0210.rows,TerminalIntegerCutBlock0210.checked⟩,⟨TerminalIntegerCutBlock0211.catalog,TerminalIntegerCutBlock0211.rows,TerminalIntegerCutBlock0211.checked⟩,⟨TerminalIntegerCutBlock0212.catalog,TerminalIntegerCutBlock0212.rows,TerminalIntegerCutBlock0212.checked⟩,⟨TerminalIntegerCutBlock0213.catalog,TerminalIntegerCutBlock0213.rows,TerminalIntegerCutBlock0213.checked⟩,⟨TerminalIntegerCutBlock0214.catalog,TerminalIntegerCutBlock0214.rows,TerminalIntegerCutBlock0214.checked⟩,⟨TerminalIntegerCutBlock0215.catalog,TerminalIntegerCutBlock0215.rows,TerminalIntegerCutBlock0215.checked⟩,⟨TerminalIntegerCutBlock0216.catalog,TerminalIntegerCutBlock0216.rows,TerminalIntegerCutBlock0216.checked⟩,⟨TerminalIntegerCutBlock0217.catalog,TerminalIntegerCutBlock0217.rows,TerminalIntegerCutBlock0217.checked⟩,⟨TerminalIntegerCutBlock0218.catalog,TerminalIntegerCutBlock0218.rows,TerminalIntegerCutBlock0218.checked⟩,⟨TerminalIntegerCutBlock0219.catalog,TerminalIntegerCutBlock0219.rows,TerminalIntegerCutBlock0219.checked⟩,⟨TerminalIntegerCutBlock0220.catalog,TerminalIntegerCutBlock0220.rows,TerminalIntegerCutBlock0220.checked⟩,⟨TerminalIntegerCutBlock0221.catalog,TerminalIntegerCutBlock0221.rows,TerminalIntegerCutBlock0221.checked⟩,⟨TerminalIntegerCutBlock0222.catalog,TerminalIntegerCutBlock0222.rows,TerminalIntegerCutBlock0222.checked⟩,⟨TerminalIntegerCutBlock0223.catalog,TerminalIntegerCutBlock0223.rows,TerminalIntegerCutBlock0223.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0208.catalog,TerminalIntegerCutBlock0208.rows,TerminalIntegerCutBlock0208.checked⟩) (Block0208.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0209.catalog,TerminalIntegerCutBlock0209.rows,TerminalIntegerCutBlock0209.checked⟩) (Block0209.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0210.catalog,TerminalIntegerCutBlock0210.rows,TerminalIntegerCutBlock0210.checked⟩) (Block0210.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0211.catalog,TerminalIntegerCutBlock0211.rows,TerminalIntegerCutBlock0211.checked⟩) (Block0211.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0212.catalog,TerminalIntegerCutBlock0212.rows,TerminalIntegerCutBlock0212.checked⟩) (Block0212.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0213.catalog,TerminalIntegerCutBlock0213.rows,TerminalIntegerCutBlock0213.checked⟩) (Block0213.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0214.catalog,TerminalIntegerCutBlock0214.rows,TerminalIntegerCutBlock0214.checked⟩) (Block0214.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0215.catalog,TerminalIntegerCutBlock0215.rows,TerminalIntegerCutBlock0215.checked⟩) (Block0215.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0216.catalog,TerminalIntegerCutBlock0216.rows,TerminalIntegerCutBlock0216.checked⟩) (Block0216.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0217.catalog,TerminalIntegerCutBlock0217.rows,TerminalIntegerCutBlock0217.checked⟩) (Block0217.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0218.catalog,TerminalIntegerCutBlock0218.rows,TerminalIntegerCutBlock0218.checked⟩) (Block0218.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0219.catalog,TerminalIntegerCutBlock0219.rows,TerminalIntegerCutBlock0219.checked⟩) (Block0219.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0220.catalog,TerminalIntegerCutBlock0220.rows,TerminalIntegerCutBlock0220.checked⟩) (Block0220.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0221.catalog,TerminalIntegerCutBlock0221.rows,TerminalIntegerCutBlock0221.checked⟩) (Block0221.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0222.catalog,TerminalIntegerCutBlock0222.rows,TerminalIntegerCutBlock0222.checked⟩) (Block0222.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0223.catalog,TerminalIntegerCutBlock0223.rows,TerminalIntegerCutBlock0223.checked⟩) (Block0223.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group13
