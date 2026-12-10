import Cloud.Late.Part0521Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0521
def b48 : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,7074237752028440),(-9518938776799475,-8839014578456656),(0,538180155470774),(-10878787173485114,-5439393586742557),(-3220991026742008,0),(-5439393586742557,0),(-3704968018825572,0)]
def b49 : Box := [(56593902016227524,61310060517579817),(332489174345336692,339563412097365133),(0,14148475504056880),(-9518938776799475,-8159090380113836),(0,1076360310941548),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]
private def batchRows_Part0521B003 : List (LatePlan × Box) := [((.land b48 (521,301,2,0)),b48),((.land b49 (521,301,3,0)),b49)]
private theorem batchOK_Part0521B003 : checkLateBatch batchRows_Part0521B003 = true := by native_decide
theorem row48 : Reaches b48 := reaches_of_batch batchOK_Part0521B003 0 rfl
theorem row49 : Reaches b49 := reaches_of_batch batchOK_Part0521B003 1 rfl
def batch003 : List (WormCoverage.Historical.Later.SourceId × Box) := [((521,301,2,0),b48),((521,301,3,0),b49)]
theorem batchGood003 : Good batch003 :=
  goodCons _ _ (row48) (goodCons _ _ (row49) (goodNil))
end Part0521
end FifthStrict.CloudLate
