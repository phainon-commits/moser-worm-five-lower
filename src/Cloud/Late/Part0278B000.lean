import Cloud.Late.Part0278Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0278
def b0 : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(-13598483966856393,-12918559768513574),(-538180155470775,0),(-16318180760227671,-10878787173485114),(334056844232012,4305441243766194),(0,5439393586742556),(0,3861523950512076)]
theorem row0 : Reaches b0 :=
  land b0 b0 (278,104,0,0) (by decide +kernel) (by decide +kernel)
def b1 : Box := [(11790396253380733,14148475504056880),(141484755040568805,155633230544625685),(0,14148475504056880),(-13598483966856393,-12238635570170754),(-1076360310941549,0),(-21757574346970227,-16318180760227671),(0,5820808843504117),(0,10878787173485113),(0,4729256630011552)]
theorem row1 : Reaches b1 :=
  land b1 b1 (278,104,1,0) (by decide +kernel) (by decide +kernel)
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((278,104,0,0),b0),((278,104,1,0),b1)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodCons _ _ (row1) (goodNil))
end Part0278
end FifthStrict.CloudLate
