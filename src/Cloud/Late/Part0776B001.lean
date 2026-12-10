import Cloud.Late.Part0776Holes
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0776
def b16 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(1076360310941548,2152720621883097),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]
def b17 : Box := [(61310060517579817,63668139768255964),(339563412097365133,353711887601422013),(0,14148475504056880),(-13598483966856393,-12238635570170754),(0,538180155470774),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0)]
def b18 : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(0,14148475504056880),(-13598483966856393,-12238635570170754),(0,2152720621883097),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0)]
private def batchRows_Part0776B001 : List (LatePlan × Box) := [((.land b16 (776,192,1,0)),b16),((.land b17 (776,199,0,0)),b17),((.land b18 (776,199,1,0)),b18)]
private theorem batchOK_Part0776B001 : checkLateBatch batchRows_Part0776B001 = true := by native_decide
theorem row16 : Reaches b16 := reaches_of_batch batchOK_Part0776B001 0 rfl
theorem row17 : Reaches b17 := reaches_of_batch batchOK_Part0776B001 1 rfl
theorem row18 : Reaches b18 := reaches_of_batch batchOK_Part0776B001 2 rfl
def batch001 : List (WormCoverage.Historical.Later.SourceId × Box) := [((776,192,1,0),b16),((776,199,0,0),b17),((776,199,1,0),b18)]
theorem batchGood001 : Good batch001 :=
  goodCons _ _ (row16) (goodCons _ _ (row17) (goodCons _ _ (row18) (goodNil)))
end Part0776
end FifthStrict.CloudLate
