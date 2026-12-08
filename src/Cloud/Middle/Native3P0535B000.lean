import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0535B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]
def boxR00L : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388)]
def boxR00LL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388)]
def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 3, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR00LR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 5]⟩,.terminal⟩] .done
def boxR00R : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 3, 10, 11, 5]⟩,(.rotate 5 .terminal)⟩] .done
def boxR01 : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(0,10878787173485113),(0,8610882487532388)]
def boxR01L : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388)]
def boxR01LL : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 3, 1, 11, 5]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR01LR : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(0,5439393586742556),(0,8610882487532388)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 3, 1, 11, 4, 5]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done
def boxR01R : Box := [(0,18864634005409174),(307729342213237151,309497901651244261),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-27196967933712784,-21757574346970227),(2152720621883097,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 10, 11, 5]⟩,.terminal⟩] .done
def boxR02 : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def boxR02L : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def boxR02LL : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def boxR02LLL : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388)]
def boxR02LLR : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 5, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR02LR : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388)]
def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 11, 5, 0]⟩,.terminal⟩] .done
def boxR02R : Box := [(9432317002704587,18864634005409174),(311266461089251372,325414936593308252),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)
def boxR03 : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def boxR03L : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def boxR03LL : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def boxR03LLL : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388)]
def boxR03LLR : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 5, 0]⟩,.terminal⟩] .done
def boxR03LR : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-21757574346970227,-16318180760227671),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388)]
def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 10, 11, 5, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done .done) .done)
def boxR03R : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def boxR03RL : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def boxR03RLL : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388)]
def boxR03RLR : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 8, 5, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩] .done
def boxR03RR : Box := [(9432317002704587,18864634005409174),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388)]
def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 10, 11, 4]⟩,.terminal⟩] .done
def boxR04 : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def boxR04L : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def boxR04LL : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def boxR04LLL : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388)]
def boxR04LLR : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def boxR04LR : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388)]
def boxR04LRL : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(0,4305441243766194),(5439393586742556,10878787173485113),(0,8610882487532388)]
def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 10, 11, 5]⟩,.terminal⟩] .done
def boxR04LRR : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(4305441243766194,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388)]
def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 10, 11, 5]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,1) .done .done) .done))
def boxR04R : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def boxR04RL : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def boxR04RLL : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388)]
def boxR04RLR : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def boxR04RR : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388)]
def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 10, 11, 4]⟩,.terminal⟩] .done
def boxR05 : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-10878787173485114,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def boxR05L : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def boxR05LL : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def boxR05LLL : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,4305441243766194),(0,5439393586742556),(0,8610882487532388)]
def boxR05LLR : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(0,5439393586742556),(0,8610882487532388)]
def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 11, 8, 5, 4, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)
def boxR05LR : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(0,8610882487532388),(5439393586742556,10878787173485113),(0,8610882487532388)]
def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 10, 11, 4]⟩,.terminal⟩] .done
def boxR05R : Box := [(4716158501352293,9432317002704587),(325414936593308252,339563412097365133),(0,14148475504056880),(-27196967933712784,-21757574346970227),(-4305441243766195,0),(-5439393586742557,0),(0,8610882487532388),(0,10878787173485113),(0,8610882487532388)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 7, 1, 5, 4, 0]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LL,boxR00LL),(ruleR00LR,boxR00LR),(ruleR00R,boxR00R),(ruleR01LL,boxR01LL),(ruleR01LR,boxR01LR),(ruleR01R,boxR01R),(ruleR02LLR,boxR02LLR),(ruleR02LR,boxR02LR),(ruleR02R,boxR02R),(ruleR03LLR,boxR03LLR),(ruleR03LR,boxR03LR),(ruleR03RLR,boxR03RLR),(ruleR03RR,boxR03RR),(ruleR04LRL,boxR04LRL),(ruleR04LRR,boxR04LRR),(ruleR04RR,boxR04RR),(ruleR05LLR,boxR05LLR),(ruleR05LR,boxR05LR),(ruleR05R,boxR05R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((535,10,0,0),boxR00),((535,10,1,0),boxR01),((535,60,0,0),boxR02),((535,60,1,0),boxR03),((535,62,0,0),boxR04),((535,62,1,0),boxR05)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((535,60,0,0),boxR02LLL),((535,60,1,0),boxR03LLL),((535,60,2,0),boxR03RLL),((535,62,0,0),boxR04LLL),((535,62,1,0),boxR04LLR),((535,62,2,0),boxR04RLL),((535,62,3,0),boxR04RLR),((535,62,4,0),boxR05LLL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 535 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 535 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 535 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 535 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (535,10,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 4 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (535,10,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem exactR02LLL : native3View.lookup (535,60,0,0) = some boxR02LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(535,60,0,0),boxR02LLL,exactR02LLL,hit⟩
theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit)
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 6 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right
theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 7 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (535,60,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem exactR03LLL : native3View.lookup (535,60,1,0) = some boxR03LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(535,60,1,0),boxR03LLL,exactR03LLL,hit⟩
theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right
theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 7 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem exactR03RLL : native3View.lookup (535,60,2,0) = some boxR03RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(535,60,2,0),boxR03RLL,exactR03RLL,hit⟩
theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit)
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right
theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (535,60,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem exactR04LLL : native3View.lookup (535,62,0,0) = some boxR04LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(535,62,0,0),boxR04LLL,exactR04LLL,hit⟩
theorem exactR04LLR : native3View.lookup (535,62,1,0) = some boxR04LLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(535,62,1,0),boxR04LLR,exactR04LLR,hit⟩
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right
theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)
theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 6 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem exactR04RLL : native3View.lookup (535,62,2,0) = some boxR04RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(535,62,2,0),boxR04RLL,exactR04RLL,hit⟩
theorem exactR04RLR : native3View.lookup (535,62,3,0) = some boxR04RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 6 rfl
theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(535,62,3,0),boxR04RLR,exactR04RLR,hit⟩
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right
theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (535,62,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem exactR05LLL : native3View.lookup (535,62,4,0) = some boxR05LLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 7 rfl
theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(535,62,4,0),boxR05LLL,exactR05LLL,hit⟩
theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)
theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right
theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 7 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (535,62,1,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
end FifthStrict.CloudMiddle.Native3P0535B000
