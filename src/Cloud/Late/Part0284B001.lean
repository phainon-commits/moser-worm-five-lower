import Cloud.Late.Part0284Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0284
def b16 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(0,4305441243766194),(-5439393586742557,0),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(-2152720621883098,0)]
theorem row16 : Reaches b16 :=
  land b16 b16 (284,347,1,0) (by decide +kernel) (by decide +kernel)
def b17 : Box := [(0,4716158501352293),(127336279536511924,141484755040568805),(7074237752028440,14148475504056880),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(2719696793371278,4079545190056917),(-2152720621883098,0)]
theorem row17 : Reaches b17 :=
  land b17 b17 (284,347,2,0) (by decide +kernel) (by decide +kernel)
def batch001 : List (WormCoverage.Historical.Later.SourceId × Box) := [((284,347,1,0),b16),((284,347,2,0),b17)]
theorem batchGood001 : Good batch001 :=
  goodCons _ _ (row16) (goodCons _ _ (row17) (goodNil))
end Part0284
end FifthStrict.CloudLate
