import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0512
import Cloud.Geometry.Block0513
import Cloud.Geometry.Block0514
import Cloud.Geometry.Block0515
import Cloud.Geometry.Block0516
import Cloud.Geometry.Block0517
import Cloud.Geometry.Block0518
import Cloud.Geometry.Block0519
import Cloud.Geometry.Block0520
import Cloud.Geometry.Block0521
import Cloud.Geometry.Block0522
import Cloud.Geometry.Block0523
import Cloud.Geometry.Block0524
import Cloud.Geometry.Block0525
import Cloud.Geometry.Block0526
import Cloud.Geometry.Block0527
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group32
def group : List Block := [⟨TerminalIntegerCutBlock0512.catalog,TerminalIntegerCutBlock0512.rows,TerminalIntegerCutBlock0512.checked⟩,⟨TerminalIntegerCutBlock0513.catalog,TerminalIntegerCutBlock0513.rows,TerminalIntegerCutBlock0513.checked⟩,⟨TerminalIntegerCutBlock0514.catalog,TerminalIntegerCutBlock0514.rows,TerminalIntegerCutBlock0514.checked⟩,⟨TerminalIntegerCutBlock0515.catalog,TerminalIntegerCutBlock0515.rows,TerminalIntegerCutBlock0515.checked⟩,⟨TerminalIntegerCutBlock0516.catalog,TerminalIntegerCutBlock0516.rows,TerminalIntegerCutBlock0516.checked⟩,⟨TerminalIntegerCutBlock0517.catalog,TerminalIntegerCutBlock0517.rows,TerminalIntegerCutBlock0517.checked⟩,⟨TerminalIntegerCutBlock0518.catalog,TerminalIntegerCutBlock0518.rows,TerminalIntegerCutBlock0518.checked⟩,⟨TerminalIntegerCutBlock0519.catalog,TerminalIntegerCutBlock0519.rows,TerminalIntegerCutBlock0519.checked⟩,⟨TerminalIntegerCutBlock0520.catalog,TerminalIntegerCutBlock0520.rows,TerminalIntegerCutBlock0520.checked⟩,⟨TerminalIntegerCutBlock0521.catalog,TerminalIntegerCutBlock0521.rows,TerminalIntegerCutBlock0521.checked⟩,⟨TerminalIntegerCutBlock0522.catalog,TerminalIntegerCutBlock0522.rows,TerminalIntegerCutBlock0522.checked⟩,⟨TerminalIntegerCutBlock0523.catalog,TerminalIntegerCutBlock0523.rows,TerminalIntegerCutBlock0523.checked⟩,⟨TerminalIntegerCutBlock0524.catalog,TerminalIntegerCutBlock0524.rows,TerminalIntegerCutBlock0524.checked⟩,⟨TerminalIntegerCutBlock0525.catalog,TerminalIntegerCutBlock0525.rows,TerminalIntegerCutBlock0525.checked⟩,⟨TerminalIntegerCutBlock0526.catalog,TerminalIntegerCutBlock0526.rows,TerminalIntegerCutBlock0526.checked⟩,⟨TerminalIntegerCutBlock0527.catalog,TerminalIntegerCutBlock0527.rows,TerminalIntegerCutBlock0527.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0512.catalog,TerminalIntegerCutBlock0512.rows,TerminalIntegerCutBlock0512.checked⟩) (Block0512.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0513.catalog,TerminalIntegerCutBlock0513.rows,TerminalIntegerCutBlock0513.checked⟩) (Block0513.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0514.catalog,TerminalIntegerCutBlock0514.rows,TerminalIntegerCutBlock0514.checked⟩) (Block0514.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0515.catalog,TerminalIntegerCutBlock0515.rows,TerminalIntegerCutBlock0515.checked⟩) (Block0515.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0516.catalog,TerminalIntegerCutBlock0516.rows,TerminalIntegerCutBlock0516.checked⟩) (Block0516.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0517.catalog,TerminalIntegerCutBlock0517.rows,TerminalIntegerCutBlock0517.checked⟩) (Block0517.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0518.catalog,TerminalIntegerCutBlock0518.rows,TerminalIntegerCutBlock0518.checked⟩) (Block0518.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0519.catalog,TerminalIntegerCutBlock0519.rows,TerminalIntegerCutBlock0519.checked⟩) (Block0519.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0520.catalog,TerminalIntegerCutBlock0520.rows,TerminalIntegerCutBlock0520.checked⟩) (Block0520.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0521.catalog,TerminalIntegerCutBlock0521.rows,TerminalIntegerCutBlock0521.checked⟩) (Block0521.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0522.catalog,TerminalIntegerCutBlock0522.rows,TerminalIntegerCutBlock0522.checked⟩) (Block0522.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0523.catalog,TerminalIntegerCutBlock0523.rows,TerminalIntegerCutBlock0523.checked⟩) (Block0523.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0524.catalog,TerminalIntegerCutBlock0524.rows,TerminalIntegerCutBlock0524.checked⟩) (Block0524.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0525.catalog,TerminalIntegerCutBlock0525.rows,TerminalIntegerCutBlock0525.checked⟩) (Block0525.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0526.catalog,TerminalIntegerCutBlock0526.rows,TerminalIntegerCutBlock0526.checked⟩) (Block0526.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0527.catalog,TerminalIntegerCutBlock0527.rows,TerminalIntegerCutBlock0527.checked⟩) (Block0527.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group32
