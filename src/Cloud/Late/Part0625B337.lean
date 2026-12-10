import Cloud.Late.Part0625Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0625
def b5392 : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(8159090380113834,10878787173485113),(-2152720621883098,0)]
def b5393 : Box := [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(7074237752028440,14148475504056880),(21077650148627406,21757574346970226),(-10166328521074207,-8610882487532389),(19037877553598947,21757574346970226),(-17018497708043186,-14247727572881734),(10878787173485113,11218749272656522),(-4843621399236970,-4305441243766195)]
private def batchRows_Part0625B337 : List (LatePlan × Box) := [((.land b5392 (625,11524,1,0)),b5392),((.land b5393 (625,11628,0,0)),b5393)]
private theorem batchOK_Part0625B337 : checkLateBatch batchRows_Part0625B337 = true := by native_decide
theorem row5392 : Reaches b5392 := reaches_of_batch batchOK_Part0625B337 0 rfl
theorem row5393 : Reaches b5393 := reaches_of_batch batchOK_Part0625B337 1 rfl
def batch337 : List (WormCoverage.Historical.Later.SourceId × Box) := [((625,11524,1,0),b5392),((625,11628,0,0),b5393)]
theorem batchGood337 : Good batch337 :=
  goodCons _ _ (row5392) (goodCons _ _ (row5393) (goodNil))
end Part0625
end FifthStrict.CloudLate
