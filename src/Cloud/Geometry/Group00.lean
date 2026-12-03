import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0000
import Cloud.Geometry.Block0001
import Cloud.Geometry.Block0002
import Cloud.Geometry.Block0003
import Cloud.Geometry.Block0004
import Cloud.Geometry.Block0005
import Cloud.Geometry.Block0006
import Cloud.Geometry.Block0007
import Cloud.Geometry.Block0008
import Cloud.Geometry.Block0009
import Cloud.Geometry.Block0010
import Cloud.Geometry.Block0011
import Cloud.Geometry.Block0012
import Cloud.Geometry.Block0013
import Cloud.Geometry.Block0014
import Cloud.Geometry.Block0015
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group00
def group : List Block := [⟨TerminalIntegerCutBlock0000.catalog,TerminalIntegerCutBlock0000.rows,TerminalIntegerCutBlock0000.checked⟩,⟨TerminalIntegerCutBlock0001.catalog,TerminalIntegerCutBlock0001.rows,TerminalIntegerCutBlock0001.checked⟩,⟨TerminalIntegerCutBlock0002.catalog,TerminalIntegerCutBlock0002.rows,TerminalIntegerCutBlock0002.checked⟩,⟨TerminalIntegerCutBlock0003.catalog,TerminalIntegerCutBlock0003.rows,TerminalIntegerCutBlock0003.checked⟩,⟨TerminalIntegerCutBlock0004.catalog,TerminalIntegerCutBlock0004.rows,TerminalIntegerCutBlock0004.checked⟩,⟨TerminalIntegerCutBlock0005.catalog,TerminalIntegerCutBlock0005.rows,TerminalIntegerCutBlock0005.checked⟩,⟨TerminalIntegerCutBlock0006.catalog,TerminalIntegerCutBlock0006.rows,TerminalIntegerCutBlock0006.checked⟩,⟨TerminalIntegerCutBlock0007.catalog,TerminalIntegerCutBlock0007.rows,TerminalIntegerCutBlock0007.checked⟩,⟨TerminalIntegerCutBlock0008.catalog,TerminalIntegerCutBlock0008.rows,TerminalIntegerCutBlock0008.checked⟩,⟨TerminalIntegerCutBlock0009.catalog,TerminalIntegerCutBlock0009.rows,TerminalIntegerCutBlock0009.checked⟩,⟨TerminalIntegerCutBlock0010.catalog,TerminalIntegerCutBlock0010.rows,TerminalIntegerCutBlock0010.checked⟩,⟨TerminalIntegerCutBlock0011.catalog,TerminalIntegerCutBlock0011.rows,TerminalIntegerCutBlock0011.checked⟩,⟨TerminalIntegerCutBlock0012.catalog,TerminalIntegerCutBlock0012.rows,TerminalIntegerCutBlock0012.checked⟩,⟨TerminalIntegerCutBlock0013.catalog,TerminalIntegerCutBlock0013.rows,TerminalIntegerCutBlock0013.checked⟩,⟨TerminalIntegerCutBlock0014.catalog,TerminalIntegerCutBlock0014.rows,TerminalIntegerCutBlock0014.checked⟩,⟨TerminalIntegerCutBlock0015.catalog,TerminalIntegerCutBlock0015.rows,TerminalIntegerCutBlock0015.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0000.catalog,TerminalIntegerCutBlock0000.rows,TerminalIntegerCutBlock0000.checked⟩) (Block0000.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0001.catalog,TerminalIntegerCutBlock0001.rows,TerminalIntegerCutBlock0001.checked⟩) (Block0001.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0002.catalog,TerminalIntegerCutBlock0002.rows,TerminalIntegerCutBlock0002.checked⟩) (Block0002.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0003.catalog,TerminalIntegerCutBlock0003.rows,TerminalIntegerCutBlock0003.checked⟩) (Block0003.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0004.catalog,TerminalIntegerCutBlock0004.rows,TerminalIntegerCutBlock0004.checked⟩) (Block0004.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0005.catalog,TerminalIntegerCutBlock0005.rows,TerminalIntegerCutBlock0005.checked⟩) (Block0005.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0006.catalog,TerminalIntegerCutBlock0006.rows,TerminalIntegerCutBlock0006.checked⟩) (Block0006.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0007.catalog,TerminalIntegerCutBlock0007.rows,TerminalIntegerCutBlock0007.checked⟩) (Block0007.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0008.catalog,TerminalIntegerCutBlock0008.rows,TerminalIntegerCutBlock0008.checked⟩) (Block0008.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0009.catalog,TerminalIntegerCutBlock0009.rows,TerminalIntegerCutBlock0009.checked⟩) (Block0009.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0010.catalog,TerminalIntegerCutBlock0010.rows,TerminalIntegerCutBlock0010.checked⟩) (Block0010.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0011.catalog,TerminalIntegerCutBlock0011.rows,TerminalIntegerCutBlock0011.checked⟩) (Block0011.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0012.catalog,TerminalIntegerCutBlock0012.rows,TerminalIntegerCutBlock0012.checked⟩) (Block0012.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0013.catalog,TerminalIntegerCutBlock0013.rows,TerminalIntegerCutBlock0013.checked⟩) (Block0013.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0014.catalog,TerminalIntegerCutBlock0014.rows,TerminalIntegerCutBlock0014.checked⟩) (Block0014.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0015.catalog,TerminalIntegerCutBlock0015.rows,TerminalIntegerCutBlock0015.checked⟩) (Block0015.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group00
