import Dec03.SemanticRoute
import Dec03.IntegerPackets
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
namespace FifthStrict.CloudRoute.InitialSamples
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def r128box : Box := [(0,75458536021636699),(0,113187804032455044),(113187804032455044,169781706048682566),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0),(-43515148693940453,0),(-34443529950129554,0)]
def r128packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,9,1,10,0]],[9]⟩
theorem r128located : AngleRoots.atRoot 128 = some r128box := by decide +kernel
theorem r128checked : DirectRoute.integerCheck EmptyLedger [] r128packet r128box = true := by decide +kernel
theorem r128strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r128box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r128packet r128box r128checked p w inside
theorem r128enters (ledger : Ledger) : SemanticRoute.Enters ledger r128box :=
  SemanticRoute.closed_root r128strict
#print axioms r128strict
#print axioms r128enters
def r471box : Box := [(0,75458536021636699),(169781706048682566,226375608064910089),(113187804032455044,226375608064910089),(0,43515148693940453),(-34443529950129554,0),(-43515148693940453,0),(0,34443529950129554),(0,43515148693940453),(0,34443529950129554)]
def r471packet : DirectRoute.IntegerPacket := ⟨#[.fan [1,72057594037927936,4,0,8,1,6,0],.fan [1,72057594037927936,4,0,12,1,10,0],.fan [1,72057594037927936,4,0,2,3,1,0],.fan [1,72057594037927936,5,0,2,3,1,4,0],.fan [1,72057594037927936,4,0,2,3,4,0],.fan [1,72057594037927936,5,0,2,3,1,6,0],.fan [1,72057594037927936,4,0,2,1,4,0],.corner [4,38026989722693120,4,0,2,1,6,0,20652678082629376,5,0,2,1,5,6,0,11689897697452544,4,0,2,1,4,0,1688028535152896,5,7,2,1,5,6,0] [6,0,0]],[9,10,11,12,13,3,4,14,6,2,1,15,0,15,9,16,1,0,0]⟩
theorem r471located : AngleRoots.atRoot 471 = some r471box := by decide +kernel
theorem r471checked : DirectRoute.integerCheck EmptyLedger [] r471packet r471box = true := by decide +kernel
theorem r471strict (p : Placement) (w : ℂ ≃ᵢ ℂ) (inside : Endpoint.NativeInside p r471box) : U4 < normArea5 p w :=
  DirectRoute.integer_strict r471packet r471box r471checked p w inside
theorem r471enters (ledger : Ledger) : SemanticRoute.Enters ledger r471box :=
  SemanticRoute.closed_root r471strict
#print axioms r471strict
#print axioms r471enters
end FifthStrict.CloudRoute.InitialSamples
