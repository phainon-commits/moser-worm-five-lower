import Cloud.Late.Part0316Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0316
def b0 : Box := [(0,2358079250676146),(113187804032455044,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(4305441243766194,8610882487532388),(2719696793371278,3399620991714097),(-2152720621883098,0)]
theorem row0 : Reaches b0 :=
  land b0 b0 (316,162,0,0) (by decide +kernel) (by decide +kernel)
def b1 : Box := [(0,4716158501352293),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(2719696793371278,5439393586742556),(-2152720621883098,0)]
theorem row1 : Reaches b1 :=
  land b1 b1 (316,162,1,0) (by decide +kernel) (by decide +kernel)
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((316,162,0,0),b0),((316,162,1,0),b1)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodCons _ _ (row1) (goodNil))
end Part0316
end FifthStrict.CloudLate
