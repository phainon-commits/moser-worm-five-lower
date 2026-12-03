import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0016
import Cloud.Geometry.Block0017
import Cloud.Geometry.Block0018
import Cloud.Geometry.Block0019
import Cloud.Geometry.Block0020
import Cloud.Geometry.Block0021
import Cloud.Geometry.Block0022
import Cloud.Geometry.Block0023
import Cloud.Geometry.Block0024
import Cloud.Geometry.Block0025
import Cloud.Geometry.Block0026
import Cloud.Geometry.Block0027
import Cloud.Geometry.Block0028
import Cloud.Geometry.Block0029
import Cloud.Geometry.Block0030
import Cloud.Geometry.Block0031
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group01
def group : List Block := [⟨TerminalIntegerCutBlock0016.catalog,TerminalIntegerCutBlock0016.rows,TerminalIntegerCutBlock0016.checked⟩,⟨TerminalIntegerCutBlock0017.catalog,TerminalIntegerCutBlock0017.rows,TerminalIntegerCutBlock0017.checked⟩,⟨TerminalIntegerCutBlock0018.catalog,TerminalIntegerCutBlock0018.rows,TerminalIntegerCutBlock0018.checked⟩,⟨TerminalIntegerCutBlock0019.catalog,TerminalIntegerCutBlock0019.rows,TerminalIntegerCutBlock0019.checked⟩,⟨TerminalIntegerCutBlock0020.catalog,TerminalIntegerCutBlock0020.rows,TerminalIntegerCutBlock0020.checked⟩,⟨TerminalIntegerCutBlock0021.catalog,TerminalIntegerCutBlock0021.rows,TerminalIntegerCutBlock0021.checked⟩,⟨TerminalIntegerCutBlock0022.catalog,TerminalIntegerCutBlock0022.rows,TerminalIntegerCutBlock0022.checked⟩,⟨TerminalIntegerCutBlock0023.catalog,TerminalIntegerCutBlock0023.rows,TerminalIntegerCutBlock0023.checked⟩,⟨TerminalIntegerCutBlock0024.catalog,TerminalIntegerCutBlock0024.rows,TerminalIntegerCutBlock0024.checked⟩,⟨TerminalIntegerCutBlock0025.catalog,TerminalIntegerCutBlock0025.rows,TerminalIntegerCutBlock0025.checked⟩,⟨TerminalIntegerCutBlock0026.catalog,TerminalIntegerCutBlock0026.rows,TerminalIntegerCutBlock0026.checked⟩,⟨TerminalIntegerCutBlock0027.catalog,TerminalIntegerCutBlock0027.rows,TerminalIntegerCutBlock0027.checked⟩,⟨TerminalIntegerCutBlock0028.catalog,TerminalIntegerCutBlock0028.rows,TerminalIntegerCutBlock0028.checked⟩,⟨TerminalIntegerCutBlock0029.catalog,TerminalIntegerCutBlock0029.rows,TerminalIntegerCutBlock0029.checked⟩,⟨TerminalIntegerCutBlock0030.catalog,TerminalIntegerCutBlock0030.rows,TerminalIntegerCutBlock0030.checked⟩,⟨TerminalIntegerCutBlock0031.catalog,TerminalIntegerCutBlock0031.rows,TerminalIntegerCutBlock0031.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0016.catalog,TerminalIntegerCutBlock0016.rows,TerminalIntegerCutBlock0016.checked⟩) (Block0016.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0017.catalog,TerminalIntegerCutBlock0017.rows,TerminalIntegerCutBlock0017.checked⟩) (Block0017.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0018.catalog,TerminalIntegerCutBlock0018.rows,TerminalIntegerCutBlock0018.checked⟩) (Block0018.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0019.catalog,TerminalIntegerCutBlock0019.rows,TerminalIntegerCutBlock0019.checked⟩) (Block0019.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0020.catalog,TerminalIntegerCutBlock0020.rows,TerminalIntegerCutBlock0020.checked⟩) (Block0020.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0021.catalog,TerminalIntegerCutBlock0021.rows,TerminalIntegerCutBlock0021.checked⟩) (Block0021.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0022.catalog,TerminalIntegerCutBlock0022.rows,TerminalIntegerCutBlock0022.checked⟩) (Block0022.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0023.catalog,TerminalIntegerCutBlock0023.rows,TerminalIntegerCutBlock0023.checked⟩) (Block0023.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0024.catalog,TerminalIntegerCutBlock0024.rows,TerminalIntegerCutBlock0024.checked⟩) (Block0024.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0025.catalog,TerminalIntegerCutBlock0025.rows,TerminalIntegerCutBlock0025.checked⟩) (Block0025.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0026.catalog,TerminalIntegerCutBlock0026.rows,TerminalIntegerCutBlock0026.checked⟩) (Block0026.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0027.catalog,TerminalIntegerCutBlock0027.rows,TerminalIntegerCutBlock0027.checked⟩) (Block0027.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0028.catalog,TerminalIntegerCutBlock0028.rows,TerminalIntegerCutBlock0028.checked⟩) (Block0028.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0029.catalog,TerminalIntegerCutBlock0029.rows,TerminalIntegerCutBlock0029.checked⟩) (Block0029.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0030.catalog,TerminalIntegerCutBlock0030.rows,TerminalIntegerCutBlock0030.checked⟩) (Block0030.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0031.catalog,TerminalIntegerCutBlock0031.rows,TerminalIntegerCutBlock0031.checked⟩) (Block0031.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group01
