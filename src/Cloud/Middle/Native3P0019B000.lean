import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0019B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,8610882487532388)]
def boxR00L : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,8610882487532388)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)
def boxR00R : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,8610882487532388)]
def boxR00RL : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]
def boxR00RLL : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]
def boxR00RLR : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,4305441243766194)]
def boxR00RR : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(4305441243766194,8610882487532388)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(0,2719696793371278),(0,8610882487532388)]
def boxR01L : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(0,2719696793371278),(0,8610882487532388)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR01R : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(0,2719696793371278),(0,8610882487532388)]
def boxR01RL : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(0,2719696793371278),(0,4305441243766194)]
def boxR01RLL : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(0,2719696793371278),(0,4305441243766194)]
def boxR01RLR : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(0,2719696793371278),(0,4305441243766194)]
def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR01RR : Box := [(56593902016227524,66026219018932111),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,-2152720621883098),(0,2719696793371278),(4305441243766194,8610882487532388)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(0,3537118876014220),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(1359848396685639,2719696793371278),(0,2152720621883097)]
def boxR02L : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(1359848396685639,2719696793371278),(0,2152720621883097)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done
def boxR02R : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(1359848396685639,2719696793371278),(0,2152720621883097)]
def boxR02RL : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(1359848396685639,2719696793371278),(0,2152720621883097)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done
def boxR02RR : Box := [(61310060517579817,66026219018932111),(99039328528398163,113187804032455044),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(1359848396685639,2719696793371278),(0,2152720621883097)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0),(0,2719696793371278),(0,2152720621883097)]
def boxR03L : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(0,2152720621883097)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 11, 7, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 2 true (.side 1 true) .terminal (.cut 0 4 true (.side 7 true) .terminal .terminal)))⟩] (.branch (1,1) .done (.branch (0,0) .done .done))
def boxR03R : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(0,2152720621883097)]
def boxR03RL : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,2152720621883097)]
def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 4, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR03RR : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(0,2152720621883097)]
def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 7, 4, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
def boxR04 : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0),(0,2719696793371278),(0,2152720621883097)]
def boxR04L : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,2719696793371278),(0,2152720621883097)]
def boxR04LL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,2152720621883097)]
def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 11, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done
def boxR04LR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(0,2152720621883097)]
def boxR04LRL : Box := [(56593902016227524,61310060517579817),(99039328528398163,106113566280426603),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(0,2152720621883097)]
def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done
def boxR04LRR : Box := [(56593902016227524,61310060517579817),(106113566280426603,113187804032455044),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,2719696793371278),(0,2152720621883097)]
def boxR04R : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(0,2719696793371278),(0,2152720621883097)]
def boxR04RL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,2719696793371278),(0,2152720621883097)]
def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR04RR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(0,2152720621883097)]
def boxR04RRL : Box := [(56593902016227524,61310060517579817),(99039328528398163,106113566280426603),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(0,2152720621883097)]
def boxR04RRR : Box := [(56593902016227524,61310060517579817),(106113566280426603,113187804032455044),(0,3537118876014220),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(0,2719696793371278),(0,2152720621883097)]
def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done
def boxR05 : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(0,8610882487532388)]
def boxR05L : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(0,8610882487532388)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 7, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done
def boxR05R : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(0,8610882487532388)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 7, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (0,0) .done (.branch (1,0) .done .done))
def boxR06 : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(0,8610882487532388)]
def boxR06L : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(0,8610882487532388)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done
def boxR06R : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(0,8610882487532388)]
def boxR06RL : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(0,4305441243766194)]
def boxR06RLL : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,7074237752028440),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(0,4305441243766194)]
def boxR06RLR : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(7074237752028440,14148475504056880),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(0,4305441243766194)]
def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR06RR : Box := [(66026219018932111,75458536021636699),(81353734148327062,83122293586334172),(0,14148475504056880),(-5439393586742557,0),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(0,5439393586742556),(4305441243766194,8610882487532388)]
def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 11, 7, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RR,boxR00RR),(ruleR01L,boxR01L),(ruleR01RLR,boxR01RLR),(ruleR01RR,boxR01RR),(ruleR02L,boxR02L),(ruleR02RL,boxR02RL),(ruleR02RR,boxR02RR),(ruleR03L,boxR03L),(ruleR03RL,boxR03RL),(ruleR03RR,boxR03RR),(ruleR04LL,boxR04LL),(ruleR04LRL,boxR04LRL),(ruleR04RL,boxR04RL),(ruleR04RRR,boxR04RRR),(ruleR05L,boxR05L),(ruleR05R,boxR05R),(ruleR06L,boxR06L),(ruleR06RLR,boxR06RLR),(ruleR06RR,boxR06RR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((19,95,0,0),boxR00),((19,102,0,0),boxR01),((19,130,0,0),boxR02),((19,140,0,0),boxR03),((19,140,1,0),boxR04),((19,207,0,0),boxR05),((19,207,1,0),boxR06)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((19,95,0,0),boxR00RLL),((19,95,1,0),boxR00RLR),((19,102,0,0),boxR01RLL),((19,140,0,0),boxR04LRR),((19,140,1,0),boxR04RRL),((19,207,0,0),boxR06RLL)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 19 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 19 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 19 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 19 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem exactR00RLL : native3View.lookup (19,95,0,0) = some boxR00RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(19,95,0,0),boxR00RLL,exactR00RLL,hit⟩
theorem exactR00RLR : native3View.lookup (19,95,1,0) = some boxR00RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(19,95,1,0),boxR00RLR,exactR00RLR,hit⟩
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (19,95,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem exactR01RLL : native3View.lookup (19,102,0,0) = some boxR01RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(19,102,0,0),boxR01RLL,exactR01RLL,hit⟩
theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (19,102,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)
theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 4 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (19,130,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)
theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (19,140,0,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)
theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)
theorem exactR04LRR : native3View.lookup (19,140,0,0) = some boxR04LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(19,140,0,0),boxR04LRR,exactR04LRR,hit⟩
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 1 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)
theorem exactR04RRL : native3View.lookup (19,140,1,0) = some boxR04RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(19,140,1,0),boxR04RRL,exactR04RRL,hit⟩
theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 1 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (19,140,1,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (19,207,0,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)
theorem exactR06RLL : native3View.lookup (19,207,0,0) = some boxR06RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(19,207,0,0),boxR06RLL,exactR06RLL,hit⟩
theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)
theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right
theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : hybridView.lookup (19,207,1,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 6 rfl
end FifthStrict.CloudMiddle.Native3P0019B000
