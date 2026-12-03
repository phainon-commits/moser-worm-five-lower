import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0048
import Cloud.Geometry.Block0049
import Cloud.Geometry.Block0050
import Cloud.Geometry.Block0051
import Cloud.Geometry.Block0052
import Cloud.Geometry.Block0053
import Cloud.Geometry.Block0054
import Cloud.Geometry.Block0055
import Cloud.Geometry.Block0056
import Cloud.Geometry.Block0057
import Cloud.Geometry.Block0058
import Cloud.Geometry.Block0059
import Cloud.Geometry.Block0060
import Cloud.Geometry.Block0061
import Cloud.Geometry.Block0062
import Cloud.Geometry.Block0063
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group03
def group : List Block := [⟨TerminalIntegerCutBlock0048.catalog,TerminalIntegerCutBlock0048.rows,TerminalIntegerCutBlock0048.checked⟩,⟨TerminalIntegerCutBlock0049.catalog,TerminalIntegerCutBlock0049.rows,TerminalIntegerCutBlock0049.checked⟩,⟨TerminalIntegerCutBlock0050.catalog,TerminalIntegerCutBlock0050.rows,TerminalIntegerCutBlock0050.checked⟩,⟨TerminalIntegerCutBlock0051.catalog,TerminalIntegerCutBlock0051.rows,TerminalIntegerCutBlock0051.checked⟩,⟨TerminalIntegerCutBlock0052.catalog,TerminalIntegerCutBlock0052.rows,TerminalIntegerCutBlock0052.checked⟩,⟨TerminalIntegerCutBlock0053.catalog,TerminalIntegerCutBlock0053.rows,TerminalIntegerCutBlock0053.checked⟩,⟨TerminalIntegerCutBlock0054.catalog,TerminalIntegerCutBlock0054.rows,TerminalIntegerCutBlock0054.checked⟩,⟨TerminalIntegerCutBlock0055.catalog,TerminalIntegerCutBlock0055.rows,TerminalIntegerCutBlock0055.checked⟩,⟨TerminalIntegerCutBlock0056.catalog,TerminalIntegerCutBlock0056.rows,TerminalIntegerCutBlock0056.checked⟩,⟨TerminalIntegerCutBlock0057.catalog,TerminalIntegerCutBlock0057.rows,TerminalIntegerCutBlock0057.checked⟩,⟨TerminalIntegerCutBlock0058.catalog,TerminalIntegerCutBlock0058.rows,TerminalIntegerCutBlock0058.checked⟩,⟨TerminalIntegerCutBlock0059.catalog,TerminalIntegerCutBlock0059.rows,TerminalIntegerCutBlock0059.checked⟩,⟨TerminalIntegerCutBlock0060.catalog,TerminalIntegerCutBlock0060.rows,TerminalIntegerCutBlock0060.checked⟩,⟨TerminalIntegerCutBlock0061.catalog,TerminalIntegerCutBlock0061.rows,TerminalIntegerCutBlock0061.checked⟩,⟨TerminalIntegerCutBlock0062.catalog,TerminalIntegerCutBlock0062.rows,TerminalIntegerCutBlock0062.checked⟩,⟨TerminalIntegerCutBlock0063.catalog,TerminalIntegerCutBlock0063.rows,TerminalIntegerCutBlock0063.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0048.catalog,TerminalIntegerCutBlock0048.rows,TerminalIntegerCutBlock0048.checked⟩) (Block0048.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0049.catalog,TerminalIntegerCutBlock0049.rows,TerminalIntegerCutBlock0049.checked⟩) (Block0049.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0050.catalog,TerminalIntegerCutBlock0050.rows,TerminalIntegerCutBlock0050.checked⟩) (Block0050.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0051.catalog,TerminalIntegerCutBlock0051.rows,TerminalIntegerCutBlock0051.checked⟩) (Block0051.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0052.catalog,TerminalIntegerCutBlock0052.rows,TerminalIntegerCutBlock0052.checked⟩) (Block0052.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0053.catalog,TerminalIntegerCutBlock0053.rows,TerminalIntegerCutBlock0053.checked⟩) (Block0053.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0054.catalog,TerminalIntegerCutBlock0054.rows,TerminalIntegerCutBlock0054.checked⟩) (Block0054.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0055.catalog,TerminalIntegerCutBlock0055.rows,TerminalIntegerCutBlock0055.checked⟩) (Block0055.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0056.catalog,TerminalIntegerCutBlock0056.rows,TerminalIntegerCutBlock0056.checked⟩) (Block0056.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0057.catalog,TerminalIntegerCutBlock0057.rows,TerminalIntegerCutBlock0057.checked⟩) (Block0057.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0058.catalog,TerminalIntegerCutBlock0058.rows,TerminalIntegerCutBlock0058.checked⟩) (Block0058.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0059.catalog,TerminalIntegerCutBlock0059.rows,TerminalIntegerCutBlock0059.checked⟩) (Block0059.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0060.catalog,TerminalIntegerCutBlock0060.rows,TerminalIntegerCutBlock0060.checked⟩) (Block0060.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0061.catalog,TerminalIntegerCutBlock0061.rows,TerminalIntegerCutBlock0061.checked⟩) (Block0061.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0062.catalog,TerminalIntegerCutBlock0062.rows,TerminalIntegerCutBlock0062.checked⟩) (Block0062.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0063.catalog,TerminalIntegerCutBlock0063.rows,TerminalIntegerCutBlock0063.checked⟩) (Block0063.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group03
