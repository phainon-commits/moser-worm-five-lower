import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0627B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(0,2152720621883097)]
def boxR00L : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(0,2152720621883097)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨14025883891994880,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨24455561647688704,[0, 9, 2, 3, 4]⟩,.terminal⟩,⟨⟨33576148498244352,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done
def boxR00R : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(0,2152720621883097)]
def boxR00RL : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(0,2152720621883097)]
def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 8, 3, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR00RR : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(0,2152720621883097)]
def boxR00RRL : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(0,2152720621883097)]
def boxR00RRR : Box := [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(0,2152720621883097)]
def boxR01 : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,10878787173485113),(0,2152720621883097)]
def boxR01L : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(0,5439393586742556),(0,2152720621883097)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨14025883891994880,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨24455561647688704,[0, 9, 2, 3, 4]⟩,.terminal⟩,⟨⟨33576148498244352,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done
def boxR01R : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(0,2152720621883097)]
def boxR01RL : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(0,2152720621883097)]
def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done
def boxR01RR : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(0,2152720621883097)]
def boxR01RRL : Box := [(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(0,2152720621883097)]
def boxR01RRR : Box := [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(0,2152720621883097)]
def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 3, 11, 4]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,10878787173485113),(0,2152720621883097)]
def boxR02L : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(0,5439393586742556),(0,2152720621883097)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨14025883891994880,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨24455561647688704,[0, 9, 2, 3, 4]⟩,.terminal⟩,⟨⟨33576148498244352,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done
def boxR02R : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,10878787173485113),(0,2152720621883097)]
def boxR02RL : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(5439393586742556,10878787173485113),(0,2152720621883097)]
def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 8, 3, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done
def boxR02RR : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(5439393586742556,10878787173485113),(0,2152720621883097)]
def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(0,2152720621883097)]
def boxR03L : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(0,2152720621883097)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨14025883891994880,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨24455561647688704,[0, 9, 2, 3, 4]⟩,.terminal⟩,⟨⟨33576148498244352,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done
def boxR03R : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(0,2152720621883097)]
def boxR03RL : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,2152720621883097)]
def boxR03RLL : Box := [(70742377520284405,75458536021636699),(311266461089251372,318340698841279812),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,2152720621883097)]
def boxR03RLR : Box := [(70742377520284405,75458536021636699),(318340698841279812,325414936593308252),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,2152720621883097)]
def boxR03RR : Box := [(70742377520284405,75458536021636699),(311266461089251372,325414936593308252),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(0,2152720621883097)]
def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 11, 5]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] .done
def boxR04 : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,10878787173485113),(0,2152720621883097)]
def boxR04L : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,0),(0,5439393586742556),(0,2152720621883097)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨14025883891994880,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨24455561647688704,[0, 9, 2, 3, 4]⟩,.terminal⟩,⟨⟨33576148498244352,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done
def boxR04R : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,0),(5439393586742556,10878787173485113),(0,2152720621883097)]
def boxR04RL : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,2152720621883097)]
def boxR04RLL : Box := [(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,2152720621883097)]
def boxR04RLR : Box := [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,2152720621883097)]
def boxR04RR : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(10878787173485113,16318180760227669),(-4305441243766195,0),(5439393586742556,10878787173485113),(0,2152720621883097)]
def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 5]⟩,.terminal⟩] .done
def boxR05 : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,10878787173485113),(0,2152720621883097)]
def boxR05L : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-8610882487532389,0),(0,5439393586742556),(0,2152720621883097)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨14025883891994880,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨24455561647688704,[0, 9, 2, 3, 4]⟩,.terminal⟩,⟨⟨33576148498244352,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done
def boxR05R : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-8610882487532389,0),(5439393586742556,10878787173485113),(0,2152720621883097)]
def boxR05RL : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,2152720621883097)]
def boxR05RLL : Box := [(70742377520284405,75458536021636699),(325414936593308252,332489174345336692),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,2152720621883097)]
def boxR05RLR : Box := [(70742377520284405,75458536021636699),(332489174345336692,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,2152720621883097)]
def boxR05RR : Box := [(70742377520284405,75458536021636699),(325414936593308252,339563412097365133),(14148475504056880,21222713256085320),(21757574346970226,24477271140341504),(-4305441243766195,-2152720621883098),(16318180760227669,21757574346970226),(-4305441243766195,0),(5439393586742556,10878787173485113),(0,2152720621883097)]
def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 3, 11, 5]⟩,(.cut 2 6 true (.side 7 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RL,boxR00RL),(ruleR01L,boxR01L),(ruleR01RL,boxR01RL),(ruleR01RRR,boxR01RRR),(ruleR02L,boxR02L),(ruleR02RL,boxR02RL),(ruleR02RR,boxR02RR),(ruleR03L,boxR03L),(ruleR03RR,boxR03RR),(ruleR04L,boxR04L),(ruleR04RR,boxR04RR),(ruleR05L,boxR05L),(ruleR05RR,boxR05RR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((627,1083,1,0),boxR00),((627,1083,2,0),boxR01),((627,1083,3,0),boxR02),((627,1083,4,0),boxR03),((627,1083,5,0),boxR04),((627,1083,6,0),boxR05)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((627,1083,2,0),boxR00RRL),((627,1083,3,0),boxR00RRR),((627,1083,4,0),boxR01RRL),((627,1083,5,0),boxR03RLL),((627,1083,6,0),boxR03RLR),((627,1083,7,0),boxR04RLL),((627,1083,8,0),boxR04RLR),((627,1083,9,0),boxR05RLL),((627,1083,10,0),boxR05RLR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 627 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 627 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 627 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 627 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)
theorem exactR00RRL : native3View.lookup (627,1083,2,0) = some boxR00RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(627,1083,2,0),boxR00RRL,exactR00RRL,hit⟩
theorem exactR00RRR : native3View.lookup (627,1083,3,0) = some boxR00RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(627,1083,3,0),boxR00RRR,exactR00RRR,hit⟩
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 7 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (627,1083,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)
theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)
theorem exactR01RRL : native3View.lookup (627,1083,4,0) = some boxR01RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(627,1083,4,0),boxR01RRL,exactR01RRL,hit⟩
theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)
theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (627,1083,2,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (627,1083,3,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem exactR03RLL : native3View.lookup (627,1083,5,0) = some boxR03RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(627,1083,5,0),boxR03RLL,exactR03RLL,hit⟩
theorem exactR03RLR : native3View.lookup (627,1083,6,0) = some boxR03RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(627,1083,6,0),boxR03RLR,exactR03RLR,hit⟩
theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 1 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right
theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR03 7 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (627,1083,4,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)
theorem exactR04RLL : native3View.lookup (627,1083,7,0) = some boxR04RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(627,1083,7,0),boxR04RLL,exactR04RLL,hit⟩
theorem exactR04RLR : native3View.lookup (627,1083,8,0) = some boxR04RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 6 rfl
theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(627,1083,8,0),boxR04RLR,exactR04RLR,hit⟩
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 1 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right
theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 6 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 7 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (627,1083,5,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)
theorem exactR05RLL : native3View.lookup (627,1083,9,0) = some boxR05RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 7 rfl
theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(627,1083,9,0),boxR05RLL,exactR05RLL,hit⟩
theorem exactR05RLR : native3View.lookup (627,1083,10,0) = some boxR05RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 8 rfl
theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(627,1083,10,0),boxR05RLR,exactR05RLR,hit⟩
theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 1 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right
theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 6 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 7 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (627,1083,6,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
end FifthStrict.CloudMiddle.Native3P0627B004
