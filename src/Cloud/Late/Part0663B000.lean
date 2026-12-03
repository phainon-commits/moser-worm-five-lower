import Cloud.Late.Part0663Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0663
def b0 : Box := [(11790396253380733,14148475504056880),(311266461089251372,339563412097365133),(212227132560853208,226375608064910089),(-24477271140341506,-23117422743655867),(-3229080932824647,-2152720621883098),(-21757574346970227,-10878787173485114),(0,6749159973988000),(0,10878787173485113),(1765222263032855,8610882487532388)]
theorem row0 : Reaches b0 :=
  land b0 b0 (663,203,0,0) (by decide +kernel) (by decide +kernel)
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((663,203,0,0),b0)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodNil)
end Part0663
end FifthStrict.CloudLate
