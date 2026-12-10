import Cloud.Late.Part0451Holes
import Cloud.Middle.LateFirstP0451B000
open MoserWorm WormCoverage WormCoverage.GlobalData WormCoverage.Historical WormCoverage.Historical.Upstream WormCoverage.Historical.Later
open FifthStrict.TerminalCutArea.Registry
namespace FifthStrict.CloudLate
set_option maxRecDepth 131072
set_option maxHeartbeats 0
namespace Part0451
def b0 : Box := [(56593902016227524,75458536021636699),(198078657056796327,212227132560853208),(221069929750888758,222838489188895868),(0,10878787173485113),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-2072741736532579),(-5439393586742557,0),(2152720621883097,3229080932824645)]
def b1 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]
def b2 : Box := [(56593902016227524,75458536021636699),(212227132560853208,226375608064910089),(219301370312881648,222838489188895868),(0,10878787173485113),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-118892868434759),(-10878787173485114,0),(2152720621883097,4305441243766194)]
private def batchRows_Part0451B000 : List (LatePlan × Box) := [((.land b0 (451,103,0,0)),b0)]
private theorem batchOK_Part0451B000 : checkLateBatch batchRows_Part0451B000 = true := by native_decide
theorem row0 : Reaches b0 := reaches_of_batch batchOK_Part0451B000 0 rfl
theorem row1 : Reaches b1 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0451B000.areaR00
theorem row2 : Reaches b2 :=
  SemanticRoute.closed_root CloudMiddle.LateFirstP0451B000.areaR01
def batch000 : List (WormCoverage.Historical.Later.SourceId × Box) := [((451,103,0,0),b0),((451,103,1,0),b1),((451,103,2,0),b2)]
theorem batchGood000 : Good batch000 :=
  goodCons _ _ (row0) (goodCons _ _ (row1) (goodCons _ _ (row2) (goodNil)))
end Part0451
end FifthStrict.CloudLate
