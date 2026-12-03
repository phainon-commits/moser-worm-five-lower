import Cloud.Geometry.BankCore
import Cloud.Geometry.Block0272
import Cloud.Geometry.Block0273
import Cloud.Geometry.Block0274
import Cloud.Geometry.Block0275
import Cloud.Geometry.Block0276
import Cloud.Geometry.Block0277
import Cloud.Geometry.Block0278
import Cloud.Geometry.Block0279
import Cloud.Geometry.Block0280
import Cloud.Geometry.Block0281
import Cloud.Geometry.Block0282
import Cloud.Geometry.Block0283
import Cloud.Geometry.Block0284
import Cloud.Geometry.Block0285
import Cloud.Geometry.Block0286
import Cloud.Geometry.Block0287
open MoserWorm WormCoverage WormCoverage.TerminalCuts
open FifthStrict.TerminalCutArea
set_option maxRecDepth 32768
set_option maxHeartbeats 0
open WormCoverage.TerminalIntegerCutRegistry
namespace FifthStrict.CloudGeometry.Group17
def group : List Block := [⟨TerminalIntegerCutBlock0272.catalog,TerminalIntegerCutBlock0272.rows,TerminalIntegerCutBlock0272.checked⟩,⟨TerminalIntegerCutBlock0273.catalog,TerminalIntegerCutBlock0273.rows,TerminalIntegerCutBlock0273.checked⟩,⟨TerminalIntegerCutBlock0274.catalog,TerminalIntegerCutBlock0274.rows,TerminalIntegerCutBlock0274.checked⟩,⟨TerminalIntegerCutBlock0275.catalog,TerminalIntegerCutBlock0275.rows,TerminalIntegerCutBlock0275.checked⟩,⟨TerminalIntegerCutBlock0276.catalog,TerminalIntegerCutBlock0276.rows,TerminalIntegerCutBlock0276.checked⟩,⟨TerminalIntegerCutBlock0277.catalog,TerminalIntegerCutBlock0277.rows,TerminalIntegerCutBlock0277.checked⟩,⟨TerminalIntegerCutBlock0278.catalog,TerminalIntegerCutBlock0278.rows,TerminalIntegerCutBlock0278.checked⟩,⟨TerminalIntegerCutBlock0279.catalog,TerminalIntegerCutBlock0279.rows,TerminalIntegerCutBlock0279.checked⟩,⟨TerminalIntegerCutBlock0280.catalog,TerminalIntegerCutBlock0280.rows,TerminalIntegerCutBlock0280.checked⟩,⟨TerminalIntegerCutBlock0281.catalog,TerminalIntegerCutBlock0281.rows,TerminalIntegerCutBlock0281.checked⟩,⟨TerminalIntegerCutBlock0282.catalog,TerminalIntegerCutBlock0282.rows,TerminalIntegerCutBlock0282.checked⟩,⟨TerminalIntegerCutBlock0283.catalog,TerminalIntegerCutBlock0283.rows,TerminalIntegerCutBlock0283.checked⟩,⟨TerminalIntegerCutBlock0284.catalog,TerminalIntegerCutBlock0284.rows,TerminalIntegerCutBlock0284.checked⟩,⟨TerminalIntegerCutBlock0285.catalog,TerminalIntegerCutBlock0285.rows,TerminalIntegerCutBlock0285.checked⟩,⟨TerminalIntegerCutBlock0286.catalog,TerminalIntegerCutBlock0286.rows,TerminalIntegerCutBlock0286.checked⟩,⟨TerminalIntegerCutBlock0287.catalog,TerminalIntegerCutBlock0287.rows,TerminalIntegerCutBlock0287.checked⟩]
theorem ok (h : OpenCuts) : Good group :=
  (add_block (b := ⟨TerminalIntegerCutBlock0272.catalog,TerminalIntegerCutBlock0272.rows,TerminalIntegerCutBlock0272.checked⟩) (Block0272.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0273.catalog,TerminalIntegerCutBlock0273.rows,TerminalIntegerCutBlock0273.checked⟩) (Block0273.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0274.catalog,TerminalIntegerCutBlock0274.rows,TerminalIntegerCutBlock0274.checked⟩) (Block0274.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0275.catalog,TerminalIntegerCutBlock0275.rows,TerminalIntegerCutBlock0275.checked⟩) (Block0275.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0276.catalog,TerminalIntegerCutBlock0276.rows,TerminalIntegerCutBlock0276.checked⟩) (Block0276.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0277.catalog,TerminalIntegerCutBlock0277.rows,TerminalIntegerCutBlock0277.checked⟩) (Block0277.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0278.catalog,TerminalIntegerCutBlock0278.rows,TerminalIntegerCutBlock0278.checked⟩) (Block0278.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0279.catalog,TerminalIntegerCutBlock0279.rows,TerminalIntegerCutBlock0279.checked⟩) (Block0279.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0280.catalog,TerminalIntegerCutBlock0280.rows,TerminalIntegerCutBlock0280.checked⟩) (Block0280.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0281.catalog,TerminalIntegerCutBlock0281.rows,TerminalIntegerCutBlock0281.checked⟩) (Block0281.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0282.catalog,TerminalIntegerCutBlock0282.rows,TerminalIntegerCutBlock0282.checked⟩) (Block0282.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0283.catalog,TerminalIntegerCutBlock0283.rows,TerminalIntegerCutBlock0283.checked⟩) (Block0283.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0284.catalog,TerminalIntegerCutBlock0284.rows,TerminalIntegerCutBlock0284.checked⟩) (Block0284.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0285.catalog,TerminalIntegerCutBlock0285.rows,TerminalIntegerCutBlock0285.checked⟩) (Block0285.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0286.catalog,TerminalIntegerCutBlock0286.rows,TerminalIntegerCutBlock0286.checked⟩) (Block0286.sound h) (add_block (b := ⟨TerminalIntegerCutBlock0287.catalog,TerminalIntegerCutBlock0287.rows,TerminalIntegerCutBlock0287.checked⟩) (Block0287.sound h) no_blocks))))))))))))))))
end FifthStrict.CloudGeometry.Group17
