import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0192
import Cloud.Geometry.Block0193
import Cloud.Geometry.Block0194
import Cloud.Geometry.Block0195
import Cloud.Geometry.Block0196
import Cloud.Geometry.Block0197
import Cloud.Geometry.Block0198
import Cloud.Geometry.Block0199
import Cloud.Geometry.Block0200
import Cloud.Geometry.Block0201
import Cloud.Geometry.Block0202
import Cloud.Geometry.Block0203
import Cloud.Geometry.Block0204
import Cloud.Geometry.Block0205
import Cloud.Geometry.Block0206
import Cloud.Geometry.Block0207
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group12
def group : List Block := [⟨TerminalIntegerCutBlock0192.catalog,TerminalIntegerCutBlock0192.rows,TerminalIntegerCutBlock0192.checked⟩,⟨TerminalIntegerCutBlock0193.catalog,TerminalIntegerCutBlock0193.rows,TerminalIntegerCutBlock0193.checked⟩,⟨TerminalIntegerCutBlock0194.catalog,TerminalIntegerCutBlock0194.rows,TerminalIntegerCutBlock0194.checked⟩,⟨TerminalIntegerCutBlock0195.catalog,TerminalIntegerCutBlock0195.rows,TerminalIntegerCutBlock0195.checked⟩,⟨TerminalIntegerCutBlock0196.catalog,TerminalIntegerCutBlock0196.rows,TerminalIntegerCutBlock0196.checked⟩,⟨TerminalIntegerCutBlock0197.catalog,TerminalIntegerCutBlock0197.rows,TerminalIntegerCutBlock0197.checked⟩,⟨TerminalIntegerCutBlock0198.catalog,TerminalIntegerCutBlock0198.rows,TerminalIntegerCutBlock0198.checked⟩,⟨TerminalIntegerCutBlock0199.catalog,TerminalIntegerCutBlock0199.rows,TerminalIntegerCutBlock0199.checked⟩,⟨TerminalIntegerCutBlock0200.catalog,TerminalIntegerCutBlock0200.rows,TerminalIntegerCutBlock0200.checked⟩,⟨TerminalIntegerCutBlock0201.catalog,TerminalIntegerCutBlock0201.rows,TerminalIntegerCutBlock0201.checked⟩,⟨TerminalIntegerCutBlock0202.catalog,TerminalIntegerCutBlock0202.rows,TerminalIntegerCutBlock0202.checked⟩,⟨TerminalIntegerCutBlock0203.catalog,TerminalIntegerCutBlock0203.rows,TerminalIntegerCutBlock0203.checked⟩,⟨TerminalIntegerCutBlock0204.catalog,TerminalIntegerCutBlock0204.rows,TerminalIntegerCutBlock0204.checked⟩,⟨TerminalIntegerCutBlock0205.catalog,TerminalIntegerCutBlock0205.rows,TerminalIntegerCutBlock0205.checked⟩,⟨TerminalIntegerCutBlock0206.catalog,TerminalIntegerCutBlock0206.rows,TerminalIntegerCutBlock0206.checked⟩,⟨TerminalIntegerCutBlock0207.catalog,TerminalIntegerCutBlock0207.rows,TerminalIntegerCutBlock0207.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0192.catalog,TerminalIntegerCutBlock0192.rows,TerminalIntegerCutBlock0192.checked⟩) (Block0192.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0193.catalog,TerminalIntegerCutBlock0193.rows,TerminalIntegerCutBlock0193.checked⟩) (Block0193.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0194.catalog,TerminalIntegerCutBlock0194.rows,TerminalIntegerCutBlock0194.checked⟩) (Block0194.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0195.catalog,TerminalIntegerCutBlock0195.rows,TerminalIntegerCutBlock0195.checked⟩) (Block0195.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0196.catalog,TerminalIntegerCutBlock0196.rows,TerminalIntegerCutBlock0196.checked⟩) (Block0196.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0197.catalog,TerminalIntegerCutBlock0197.rows,TerminalIntegerCutBlock0197.checked⟩) (Block0197.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0198.catalog,TerminalIntegerCutBlock0198.rows,TerminalIntegerCutBlock0198.checked⟩) (Block0198.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0199.catalog,TerminalIntegerCutBlock0199.rows,TerminalIntegerCutBlock0199.checked⟩) (Block0199.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0200.catalog,TerminalIntegerCutBlock0200.rows,TerminalIntegerCutBlock0200.checked⟩) (Block0200.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0201.catalog,TerminalIntegerCutBlock0201.rows,TerminalIntegerCutBlock0201.checked⟩) (Block0201.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0202.catalog,TerminalIntegerCutBlock0202.rows,TerminalIntegerCutBlock0202.checked⟩) (Block0202.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0203.catalog,TerminalIntegerCutBlock0203.rows,TerminalIntegerCutBlock0203.checked⟩) (Block0203.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0204.catalog,TerminalIntegerCutBlock0204.rows,TerminalIntegerCutBlock0204.checked⟩) (Block0204.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0205.catalog,TerminalIntegerCutBlock0205.rows,TerminalIntegerCutBlock0205.checked⟩) (Block0205.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0206.catalog,TerminalIntegerCutBlock0206.rows,TerminalIntegerCutBlock0206.checked⟩) (Block0206.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0207.catalog,TerminalIntegerCutBlock0207.rows,TerminalIntegerCutBlock0207.checked⟩) (Block0207.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group12
