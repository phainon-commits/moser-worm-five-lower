import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0256
import Cloud.Geometry.Block0257
import Cloud.Geometry.Block0258
import Cloud.Geometry.Block0259
import Cloud.Geometry.Block0260
import Cloud.Geometry.Block0261
import Cloud.Geometry.Block0262
import Cloud.Geometry.Block0263
import Cloud.Geometry.Block0264
import Cloud.Geometry.Block0265
import Cloud.Geometry.Block0266
import Cloud.Geometry.Block0267
import Cloud.Geometry.Block0268
import Cloud.Geometry.Block0269
import Cloud.Geometry.Block0270
import Cloud.Geometry.Block0271
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group16
def group : List Block := [⟨TerminalIntegerCutBlock0256.catalog,TerminalIntegerCutBlock0256.rows,TerminalIntegerCutBlock0256.checked⟩,⟨TerminalIntegerCutBlock0257.catalog,TerminalIntegerCutBlock0257.rows,TerminalIntegerCutBlock0257.checked⟩,⟨TerminalIntegerCutBlock0258.catalog,TerminalIntegerCutBlock0258.rows,TerminalIntegerCutBlock0258.checked⟩,⟨TerminalIntegerCutBlock0259.catalog,TerminalIntegerCutBlock0259.rows,TerminalIntegerCutBlock0259.checked⟩,⟨TerminalIntegerCutBlock0260.catalog,TerminalIntegerCutBlock0260.rows,TerminalIntegerCutBlock0260.checked⟩,⟨TerminalIntegerCutBlock0261.catalog,TerminalIntegerCutBlock0261.rows,TerminalIntegerCutBlock0261.checked⟩,⟨TerminalIntegerCutBlock0262.catalog,TerminalIntegerCutBlock0262.rows,TerminalIntegerCutBlock0262.checked⟩,⟨TerminalIntegerCutBlock0263.catalog,TerminalIntegerCutBlock0263.rows,TerminalIntegerCutBlock0263.checked⟩,⟨TerminalIntegerCutBlock0264.catalog,TerminalIntegerCutBlock0264.rows,TerminalIntegerCutBlock0264.checked⟩,⟨TerminalIntegerCutBlock0265.catalog,TerminalIntegerCutBlock0265.rows,TerminalIntegerCutBlock0265.checked⟩,⟨TerminalIntegerCutBlock0266.catalog,TerminalIntegerCutBlock0266.rows,TerminalIntegerCutBlock0266.checked⟩,⟨TerminalIntegerCutBlock0267.catalog,TerminalIntegerCutBlock0267.rows,TerminalIntegerCutBlock0267.checked⟩,⟨TerminalIntegerCutBlock0268.catalog,TerminalIntegerCutBlock0268.rows,TerminalIntegerCutBlock0268.checked⟩,⟨TerminalIntegerCutBlock0269.catalog,TerminalIntegerCutBlock0269.rows,TerminalIntegerCutBlock0269.checked⟩,⟨TerminalIntegerCutBlock0270.catalog,TerminalIntegerCutBlock0270.rows,TerminalIntegerCutBlock0270.checked⟩,⟨TerminalIntegerCutBlock0271.catalog,TerminalIntegerCutBlock0271.rows,TerminalIntegerCutBlock0271.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0256.catalog,TerminalIntegerCutBlock0256.rows,TerminalIntegerCutBlock0256.checked⟩) (Block0256.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0257.catalog,TerminalIntegerCutBlock0257.rows,TerminalIntegerCutBlock0257.checked⟩) (Block0257.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0258.catalog,TerminalIntegerCutBlock0258.rows,TerminalIntegerCutBlock0258.checked⟩) (Block0258.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0259.catalog,TerminalIntegerCutBlock0259.rows,TerminalIntegerCutBlock0259.checked⟩) (Block0259.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0260.catalog,TerminalIntegerCutBlock0260.rows,TerminalIntegerCutBlock0260.checked⟩) (Block0260.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0261.catalog,TerminalIntegerCutBlock0261.rows,TerminalIntegerCutBlock0261.checked⟩) (Block0261.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0262.catalog,TerminalIntegerCutBlock0262.rows,TerminalIntegerCutBlock0262.checked⟩) (Block0262.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0263.catalog,TerminalIntegerCutBlock0263.rows,TerminalIntegerCutBlock0263.checked⟩) (Block0263.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0264.catalog,TerminalIntegerCutBlock0264.rows,TerminalIntegerCutBlock0264.checked⟩) (Block0264.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0265.catalog,TerminalIntegerCutBlock0265.rows,TerminalIntegerCutBlock0265.checked⟩) (Block0265.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0266.catalog,TerminalIntegerCutBlock0266.rows,TerminalIntegerCutBlock0266.checked⟩) (Block0266.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0267.catalog,TerminalIntegerCutBlock0267.rows,TerminalIntegerCutBlock0267.checked⟩) (Block0267.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0268.catalog,TerminalIntegerCutBlock0268.rows,TerminalIntegerCutBlock0268.checked⟩) (Block0268.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0269.catalog,TerminalIntegerCutBlock0269.rows,TerminalIntegerCutBlock0269.checked⟩) (Block0269.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0270.catalog,TerminalIntegerCutBlock0270.rows,TerminalIntegerCutBlock0270.checked⟩) (Block0270.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0271.catalog,TerminalIntegerCutBlock0271.rows,TerminalIntegerCutBlock0271.checked⟩) (Block0271.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group16
