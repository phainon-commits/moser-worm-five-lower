import Cloud.Late.Part0882Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0882
def b160 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,8159090380113834),(0,2152720621883097)]
def b161 : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-4305441243766195,0),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,8159090380113834),(0,2152720621883097)]
private def batchRows_Part0882B010 : List (LatePlan × Box) := [((.land b160 (882,3976,9,0)),b160),((.land b161 (882,3976,10,0)),b161)]
private theorem batchOK_Part0882B010 : checkLateBatch batchRows_Part0882B010 = true := by native_decide
theorem row160 : Reaches b160 := reaches_of_batch batchOK_Part0882B010 0 rfl
theorem row161 : Reaches b161 := reaches_of_batch batchOK_Part0882B010 1 rfl
def batch010 : List (WormCoverage.Historical.Later.SourceId × Box) := [((882,3976,9,0),b160),((882,3976,10,0),b161)]
theorem batchGood010 : Good batch010 :=
  goodCons _ _ (row160) (goodCons _ _ (row161) (goodNil))
end Part0882
end FifthStrict.CloudLate
