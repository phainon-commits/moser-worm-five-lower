import Cloud.Late.Part0531Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0531
def b64 : Box := [(61310060517579817,66026219018932111),(332489174345336692,336026293221350912),(3537118876014220,4421398595017775),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(0,1359848396685639),(0,538180155470774)]
def b65 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(3537118876014220,7074237752028440),(-5439393586742557,-2719696793371279),(-2152720621883098,-1076360310941549),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098),(0,1359848396685639),(0,1076360310941548)]
private def batchRows_Part0531B004 : List (LatePlan × Box) := [((.land b64 (531,358,0,0)),b64),((.land b65 (531,358,1,0)),b65)]
private theorem batchOK_Part0531B004 : checkLateBatch batchRows_Part0531B004 = true := by native_decide
theorem row64 : Reaches b64 := reaches_of_batch batchOK_Part0531B004 0 rfl
theorem row65 : Reaches b65 := reaches_of_batch batchOK_Part0531B004 1 rfl
def batch004 : List (WormCoverage.Historical.Later.SourceId × Box) := [((531,358,0,0),b64),((531,358,1,0),b65)]
theorem batchGood004 : Good batch004 :=
  goodCons _ _ (row64) (goodCons _ _ (row65) (goodNil))
end Part0531
end FifthStrict.CloudLate
