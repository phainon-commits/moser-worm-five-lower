import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0111B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(0,28296951008113761),(1359848396685639,2719696793371278),(0,2152720621883097),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def boxR00L : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(0,14148475504056880),(1359848396685639,2719696793371278),(0,2152720621883097),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,0) (.branch (1,1) .done .done) .done) .done)
def boxR00R : Box := [(14148475504056880,18864634005409174),(84890853024341283,99039328528398163),(14148475504056880,28296951008113761),(1359848396685639,2719696793371278),(0,2152720621883097),(0,10878787173485113),(0,8610882487532388),(-10878787173485114,0),(0,8610882487532388)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(9432317002704587,11790396253380733),(106113566280426603,113187804032455044),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def boxR01L : Box := [(9432317002704587,11790396253380733),(106113566280426603,113187804032455044),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨47157988771419904,[0, 2, 5, 1, 4]⟩,.terminal⟩,⟨⟨13126798244537600,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨11772807021970432,[0, 2, 1, 4, 7]⟩,.terminal⟩] (.branch (1,3) .done (.branch (1,1) .done (.branch (0,3) .done .done)))
def boxR01R : Box := [(9432317002704587,11790396253380733),(106113566280426603,113187804032455044),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 6, 4, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(28296951008113761,31834069884127981),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777)]
def boxR02L : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(28296951008113761,31834069884127981),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777)]
def boxR02LL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(28296951008113761,31834069884127981),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,12916323731298582)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done
def boxR02LR : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(28296951008113761,31834069884127981),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(8610882487532388,12916323731298582),(-5439393586742557,0),(12916323731298582,17221764975064777)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 3, 11, 4, 12]⟩,.terminal⟩] .done
def boxR02R : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(28296951008113761,31834069884127981),(10878787173485113,16318180760227669),(0,8610882487532388),(0,5439393586742556),(12916323731298582,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR03 : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(28296951008113761,31834069884127981),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777)]
def boxR03L : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(28296951008113761,31834069884127981),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,17221764975064777)]
def boxR03LL : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(28296951008113761,31834069884127981),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(8610882487532388,12916323731298582)]
def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 4, 7, 12]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done
def boxR03LR : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(28296951008113761,31834069884127981),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,12916323731298582),(-5439393586742557,0),(12916323731298582,17221764975064777)]
def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 3, 11, 4, 12]⟩,.terminal⟩] .done
def boxR03R : Box := [(0,4716158501352293),(99039328528398163,113187804032455044),(28296951008113761,31834069884127981),(10878787173485113,16318180760227669),(0,8610882487532388),(5439393586742556,10878787173485113),(12916323731298582,17221764975064777),(-5439393586742557,0),(8610882487532388,17221764975064777)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR04 : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(0,17221764975064777),(10878787173485113,13598483966856391),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]
def boxR04L : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(0,8610882487532388),(10878787173485113,13598483966856391),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨59877921793104896,[4, 0, 2, 5, 1, 6]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3235556599208448,[7, 0, 2, 3, 1, 6]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8944115645614592,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done
def boxR04R : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(10878787173485113,13598483966856391),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]
def boxR04RL : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(10878787173485113,13598483966856391),(0,8610882487532388),(-21757574346970227,-10878787173485114),(0,17221764975064777)]
def ruleR04RL : FullHigh.Rule := .corner [⟨⟨59877921793104896,[4, 0, 2, 5, 1, 6]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3235556599208448,[7, 0, 2, 3, 1, 6]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8944115645614592,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done
def boxR04RR : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(10878787173485113,13598483966856391),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]
def boxR04RRL : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(10878787173485113,13598483966856391),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(0,8610882487532388)]
def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,1) .done (.branch (2,0) .done (.branch (2,3) .done .done))) .done)
def boxR04RRR : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(10878787173485113,13598483966856391),(8610882487532388,17221764975064777),(-21757574346970227,-10878787173485114),(8610882487532388,17221764975064777)]
def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 5, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)
def boxR05 : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(0,17221764975064777),(10878787173485113,13598483966856391),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def boxR05L : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(0,8610882487532388),(10878787173485113,13598483966856391),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨59877921793104896,[4, 0, 2, 5, 1, 6]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3235556599208448,[7, 0, 2, 3, 1, 6]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8944115645614592,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done
def boxR05R : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(10878787173485113,13598483966856391),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def boxR05RL : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(10878787173485113,13598483966856391),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]
def ruleR05RL : FullHigh.Rule := .corner [⟨⟨59877921793104896,[4, 0, 2, 5, 1, 6]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3235556599208448,[7, 0, 2, 3, 1, 6]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8944115645614592,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done
def boxR05RR : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(10878787173485113,13598483966856391),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def boxR05RRL : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(10878787173485113,13598483966856391),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388)]
def boxR05RRR : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(0,28296951008113761),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(10878787173485113,13598483966856391),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777)]
def boxR06 : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(28296951008113761,56593902016227522),(8159090380113834,10878787173485113),(0,17221764975064777),(10878787173485113,13598483966856391),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]
def boxR06L : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(28296951008113761,56593902016227522),(8159090380113834,10878787173485113),(0,8610882487532388),(10878787173485113,13598483966856391),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨59877921793104896,[4, 0, 2, 5, 1, 6]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3235556599208448,[7, 0, 2, 3, 1, 6]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8944115645614592,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done
def boxR06R : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(28296951008113761,56593902016227522),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(10878787173485113,13598483966856391),(0,17221764975064777),(-21757574346970227,-10878787173485114),(0,17221764975064777)]
def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 5, 1, 6, 4]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,1) .done .done) .done))
def boxR07 : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(28296951008113761,56593902016227522),(8159090380113834,10878787173485113),(0,17221764975064777),(10878787173485113,13598483966856391),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def boxR07L : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(28296951008113761,56593902016227522),(8159090380113834,10878787173485113),(0,8610882487532388),(10878787173485113,13598483966856391),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def ruleR07L : FullHigh.Rule := .corner [⟨⟨59877921793104896,[4, 0, 2, 5, 1, 6]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3235556599208448,[7, 0, 2, 3, 1, 6]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8944115645614592,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done
def boxR07R : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(28296951008113761,56593902016227522),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(10878787173485113,13598483966856391),(0,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def boxR07RL : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(28296951008113761,56593902016227522),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(10878787173485113,13598483966856391),(0,8610882487532388),(-10878787173485114,0),(0,17221764975064777)]
def ruleR07RL : FullHigh.Rule := .corner [⟨⟨59877921793104896,[4, 0, 2, 5, 1, 6]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3235556599208448,[7, 0, 2, 3, 1, 6]⟩,(.cut 0 2 true (.side 0 true) .terminal .terminal)⟩,⟨⟨8944115645614592,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done
def boxR07RR : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(28296951008113761,56593902016227522),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(10878787173485113,13598483966856391),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,17221764975064777)]
def boxR07RRL : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(28296951008113761,56593902016227522),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(10878787173485113,13598483966856391),(8610882487532388,17221764975064777),(-10878787173485114,0),(0,8610882487532388)]
def boxR07RRR : Box := [(0,9432317002704587),(99039328528398163,113187804032455044),(28296951008113761,56593902016227522),(8159090380113834,10878787173485113),(8610882487532388,17221764975064777),(10878787173485113,13598483966856391),(8610882487532388,17221764975064777),(-10878787173485114,0),(8610882487532388,17221764975064777)]
def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 4, 12]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02LL,boxR02LL),(ruleR02LR,boxR02LR),(ruleR02R,boxR02R),(ruleR03LL,boxR03LL),(ruleR03LR,boxR03LR),(ruleR03R,boxR03R),(ruleR04L,boxR04L),(ruleR04RL,boxR04RL),(ruleR04RRL,boxR04RRL),(ruleR04RRR,boxR04RRR),(ruleR05L,boxR05L),(ruleR05RL,boxR05RL),(ruleR06L,boxR06L),(ruleR06R,boxR06R),(ruleR07L,boxR07L),(ruleR07RL,boxR07RL),(ruleR07RRR,boxR07RRR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((111,27,0,0),boxR00),((111,120,0,0),boxR01),((111,143,0,0),boxR02),((111,143,1,0),boxR03),((111,201,0,0),boxR04),((111,201,1,0),boxR05),((111,201,2,0),boxR06),((111,201,3,0),boxR07)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((111,201,0,0),boxR05RRL),((111,201,1,0),boxR05RRR),((111,201,2,0),boxR07RRL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 111 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 111 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 111 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 111 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (111,27,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (111,120,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit)
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 8 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (111,143,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)
theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (111,143,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)
theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)
theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)
theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 8 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (111,201,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)
theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)
theorem exactR05RRL : native3View.lookup (111,201,0,0) = some boxR05RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(111,201,0,0),boxR05RRL,exactR05RRL,hit⟩
theorem exactR05RRR : native3View.lookup (111,201,1,0) = some boxR05RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(111,201,1,0),boxR05RRR,exactR05RRR,hit⟩
theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (111,201,1,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)
theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : hybridView.lookup (111,201,2,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 6 rfl
theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)
theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)
theorem exactR07RRL : native3View.lookup (111,201,2,0) = some boxR07RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(111,201,2,0),boxR07RRL,exactR07RRL,hit⟩
theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 20 rfl
theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)
theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 8 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right
theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right
theorem source_R07 : hybridView.lookup (111,201,3,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 7 rfl
end FifthStrict.CloudMiddle.Native3P0111B000
