import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0160
import Cloud.Geometry.Block0161
import Cloud.Geometry.Block0162
import Cloud.Geometry.Block0163
import Cloud.Geometry.Block0164
import Cloud.Geometry.Block0165
import Cloud.Geometry.Block0166
import Cloud.Geometry.Block0167
import Cloud.Geometry.Block0168
import Cloud.Geometry.Block0169
import Cloud.Geometry.Block0170
import Cloud.Geometry.Block0171
import Cloud.Geometry.Block0172
import Cloud.Geometry.Block0173
import Cloud.Geometry.Block0174
import Cloud.Geometry.Block0175
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group10
def group : List Block := [⟨TerminalIntegerCutBlock0160.catalog,TerminalIntegerCutBlock0160.rows,TerminalIntegerCutBlock0160.checked⟩,⟨TerminalIntegerCutBlock0161.catalog,TerminalIntegerCutBlock0161.rows,TerminalIntegerCutBlock0161.checked⟩,⟨TerminalIntegerCutBlock0162.catalog,TerminalIntegerCutBlock0162.rows,TerminalIntegerCutBlock0162.checked⟩,⟨TerminalIntegerCutBlock0163.catalog,TerminalIntegerCutBlock0163.rows,TerminalIntegerCutBlock0163.checked⟩,⟨TerminalIntegerCutBlock0164.catalog,TerminalIntegerCutBlock0164.rows,TerminalIntegerCutBlock0164.checked⟩,⟨TerminalIntegerCutBlock0165.catalog,TerminalIntegerCutBlock0165.rows,TerminalIntegerCutBlock0165.checked⟩,⟨TerminalIntegerCutBlock0166.catalog,TerminalIntegerCutBlock0166.rows,TerminalIntegerCutBlock0166.checked⟩,⟨TerminalIntegerCutBlock0167.catalog,TerminalIntegerCutBlock0167.rows,TerminalIntegerCutBlock0167.checked⟩,⟨TerminalIntegerCutBlock0168.catalog,TerminalIntegerCutBlock0168.rows,TerminalIntegerCutBlock0168.checked⟩,⟨TerminalIntegerCutBlock0169.catalog,TerminalIntegerCutBlock0169.rows,TerminalIntegerCutBlock0169.checked⟩,⟨TerminalIntegerCutBlock0170.catalog,TerminalIntegerCutBlock0170.rows,TerminalIntegerCutBlock0170.checked⟩,⟨TerminalIntegerCutBlock0171.catalog,TerminalIntegerCutBlock0171.rows,TerminalIntegerCutBlock0171.checked⟩,⟨TerminalIntegerCutBlock0172.catalog,TerminalIntegerCutBlock0172.rows,TerminalIntegerCutBlock0172.checked⟩,⟨TerminalIntegerCutBlock0173.catalog,TerminalIntegerCutBlock0173.rows,TerminalIntegerCutBlock0173.checked⟩,⟨TerminalIntegerCutBlock0174.catalog,TerminalIntegerCutBlock0174.rows,TerminalIntegerCutBlock0174.checked⟩,⟨TerminalIntegerCutBlock0175.catalog,TerminalIntegerCutBlock0175.rows,TerminalIntegerCutBlock0175.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0160.catalog,TerminalIntegerCutBlock0160.rows,TerminalIntegerCutBlock0160.checked⟩) (Block0160.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0161.catalog,TerminalIntegerCutBlock0161.rows,TerminalIntegerCutBlock0161.checked⟩) (Block0161.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0162.catalog,TerminalIntegerCutBlock0162.rows,TerminalIntegerCutBlock0162.checked⟩) (Block0162.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0163.catalog,TerminalIntegerCutBlock0163.rows,TerminalIntegerCutBlock0163.checked⟩) (Block0163.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0164.catalog,TerminalIntegerCutBlock0164.rows,TerminalIntegerCutBlock0164.checked⟩) (Block0164.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0165.catalog,TerminalIntegerCutBlock0165.rows,TerminalIntegerCutBlock0165.checked⟩) (Block0165.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0166.catalog,TerminalIntegerCutBlock0166.rows,TerminalIntegerCutBlock0166.checked⟩) (Block0166.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0167.catalog,TerminalIntegerCutBlock0167.rows,TerminalIntegerCutBlock0167.checked⟩) (Block0167.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0168.catalog,TerminalIntegerCutBlock0168.rows,TerminalIntegerCutBlock0168.checked⟩) (Block0168.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0169.catalog,TerminalIntegerCutBlock0169.rows,TerminalIntegerCutBlock0169.checked⟩) (Block0169.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0170.catalog,TerminalIntegerCutBlock0170.rows,TerminalIntegerCutBlock0170.checked⟩) (Block0170.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0171.catalog,TerminalIntegerCutBlock0171.rows,TerminalIntegerCutBlock0171.checked⟩) (Block0171.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0172.catalog,TerminalIntegerCutBlock0172.rows,TerminalIntegerCutBlock0172.checked⟩) (Block0172.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0173.catalog,TerminalIntegerCutBlock0173.rows,TerminalIntegerCutBlock0173.checked⟩) (Block0173.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0174.catalog,TerminalIntegerCutBlock0174.rows,TerminalIntegerCutBlock0174.checked⟩) (Block0174.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0175.catalog,TerminalIntegerCutBlock0175.rows,TerminalIntegerCutBlock0175.checked⟩) (Block0175.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group10
