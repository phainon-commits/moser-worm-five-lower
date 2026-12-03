import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0112
import Cloud.Geometry.Block0113
import Cloud.Geometry.Block0114
import Cloud.Geometry.Block0115
import Cloud.Geometry.Block0116
import Cloud.Geometry.Block0117
import Cloud.Geometry.Block0118
import Cloud.Geometry.Block0119
import Cloud.Geometry.Block0120
import Cloud.Geometry.Block0121
import Cloud.Geometry.Block0122
import Cloud.Geometry.Block0123
import Cloud.Geometry.Block0124
import Cloud.Geometry.Block0125
import Cloud.Geometry.Block0126
import Cloud.Geometry.Block0127
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group07
def group : List Block := [⟨TerminalIntegerCutBlock0112.catalog,TerminalIntegerCutBlock0112.rows,TerminalIntegerCutBlock0112.checked⟩,⟨TerminalIntegerCutBlock0113.catalog,TerminalIntegerCutBlock0113.rows,TerminalIntegerCutBlock0113.checked⟩,⟨TerminalIntegerCutBlock0114.catalog,TerminalIntegerCutBlock0114.rows,TerminalIntegerCutBlock0114.checked⟩,⟨TerminalIntegerCutBlock0115.catalog,TerminalIntegerCutBlock0115.rows,TerminalIntegerCutBlock0115.checked⟩,⟨TerminalIntegerCutBlock0116.catalog,TerminalIntegerCutBlock0116.rows,TerminalIntegerCutBlock0116.checked⟩,⟨TerminalIntegerCutBlock0117.catalog,TerminalIntegerCutBlock0117.rows,TerminalIntegerCutBlock0117.checked⟩,⟨TerminalIntegerCutBlock0118.catalog,TerminalIntegerCutBlock0118.rows,TerminalIntegerCutBlock0118.checked⟩,⟨TerminalIntegerCutBlock0119.catalog,TerminalIntegerCutBlock0119.rows,TerminalIntegerCutBlock0119.checked⟩,⟨TerminalIntegerCutBlock0120.catalog,TerminalIntegerCutBlock0120.rows,TerminalIntegerCutBlock0120.checked⟩,⟨TerminalIntegerCutBlock0121.catalog,TerminalIntegerCutBlock0121.rows,TerminalIntegerCutBlock0121.checked⟩,⟨TerminalIntegerCutBlock0122.catalog,TerminalIntegerCutBlock0122.rows,TerminalIntegerCutBlock0122.checked⟩,⟨TerminalIntegerCutBlock0123.catalog,TerminalIntegerCutBlock0123.rows,TerminalIntegerCutBlock0123.checked⟩,⟨TerminalIntegerCutBlock0124.catalog,TerminalIntegerCutBlock0124.rows,TerminalIntegerCutBlock0124.checked⟩,⟨TerminalIntegerCutBlock0125.catalog,TerminalIntegerCutBlock0125.rows,TerminalIntegerCutBlock0125.checked⟩,⟨TerminalIntegerCutBlock0126.catalog,TerminalIntegerCutBlock0126.rows,TerminalIntegerCutBlock0126.checked⟩,⟨TerminalIntegerCutBlock0127.catalog,TerminalIntegerCutBlock0127.rows,TerminalIntegerCutBlock0127.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0112.catalog,TerminalIntegerCutBlock0112.rows,TerminalIntegerCutBlock0112.checked⟩) (Block0112.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0113.catalog,TerminalIntegerCutBlock0113.rows,TerminalIntegerCutBlock0113.checked⟩) (Block0113.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0114.catalog,TerminalIntegerCutBlock0114.rows,TerminalIntegerCutBlock0114.checked⟩) (Block0114.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0115.catalog,TerminalIntegerCutBlock0115.rows,TerminalIntegerCutBlock0115.checked⟩) (Block0115.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0116.catalog,TerminalIntegerCutBlock0116.rows,TerminalIntegerCutBlock0116.checked⟩) (Block0116.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0117.catalog,TerminalIntegerCutBlock0117.rows,TerminalIntegerCutBlock0117.checked⟩) (Block0117.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0118.catalog,TerminalIntegerCutBlock0118.rows,TerminalIntegerCutBlock0118.checked⟩) (Block0118.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0119.catalog,TerminalIntegerCutBlock0119.rows,TerminalIntegerCutBlock0119.checked⟩) (Block0119.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0120.catalog,TerminalIntegerCutBlock0120.rows,TerminalIntegerCutBlock0120.checked⟩) (Block0120.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0121.catalog,TerminalIntegerCutBlock0121.rows,TerminalIntegerCutBlock0121.checked⟩) (Block0121.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0122.catalog,TerminalIntegerCutBlock0122.rows,TerminalIntegerCutBlock0122.checked⟩) (Block0122.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0123.catalog,TerminalIntegerCutBlock0123.rows,TerminalIntegerCutBlock0123.checked⟩) (Block0123.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0124.catalog,TerminalIntegerCutBlock0124.rows,TerminalIntegerCutBlock0124.checked⟩) (Block0124.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0125.catalog,TerminalIntegerCutBlock0125.rows,TerminalIntegerCutBlock0125.checked⟩) (Block0125.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0126.catalog,TerminalIntegerCutBlock0126.rows,TerminalIntegerCutBlock0126.checked⟩) (Block0126.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0127.catalog,TerminalIntegerCutBlock0127.rows,TerminalIntegerCutBlock0127.checked⟩) (Block0127.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group07
