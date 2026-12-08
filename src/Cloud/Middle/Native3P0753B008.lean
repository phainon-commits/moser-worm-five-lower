import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0753B008
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,0)]
def boxR00L : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,0)]
def boxR00LL : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]
def boxR00LLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]
def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 3, 1, 5, 10]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR00LLR : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]
def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨38973644610853120,[2, 9, 1, 4, 10, 0]⟩,.terminal⟩,⟨⟨14834511686960128,[0, 2, 9, 1, 4]⟩,.terminal⟩,⟨⟨18249437740114688,[0, 2, 12, 9, 3, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR00LR : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨38973644610853120,[2, 9, 1, 4, 10, 0]⟩,.terminal⟩,⟨⟨14834511686960128,[0, 2, 9, 1, 4]⟩,.terminal⟩,⟨⟨18249437740114688,[0, 2, 12, 9, 3, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR00R : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,0)]
def boxR00RL : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]
def boxR00RLL : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]
def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 9, 3, 1, 5, 10]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR00RLR : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]
def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨38973644610853120,[2, 9, 1, 4, 10, 0]⟩,.terminal⟩,⟨⟨14834511686960128,[0, 2, 9, 1, 4]⟩,.terminal⟩,⟨⟨18249437740114688,[0, 2, 12, 9, 3, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR00RR : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]
def ruleR00RR : FullHigh.Rule := .corner [⟨⟨38973644610853120,[2, 9, 1, 4, 10, 0]⟩,.terminal⟩,⟨⟨14834511686960128,[0, 2, 9, 1, 4]⟩,.terminal⟩,⟨⟨18249437740114688,[0, 2, 12, 9, 3, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,0)]
def boxR01L : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,0)]
def boxR01LL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]
def boxR01LLL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]
def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1]⟩,.terminal⟩] .done
def boxR01LLR : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]
def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨38973644610853120,[2, 9, 1, 4, 10, 0]⟩,.terminal⟩,⟨⟨14834511686960128,[0, 2, 9, 1, 4]⟩,.terminal⟩,⟨⟨18249437740114688,[0, 2, 12, 9, 3, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR01LR : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]
def ruleR01LR : FullHigh.Rule := .corner [⟨⟨38973644610853120,[2, 9, 1, 4, 10, 0]⟩,.terminal⟩,⟨⟨14834511686960128,[0, 2, 9, 1, 4]⟩,.terminal⟩,⟨⟨18249437740114688,[0, 2, 12, 9, 3, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR01R : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,0)]
def boxR01RL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]
def boxR01RLL : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]
def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 3, 1]⟩,.terminal⟩] .done
def boxR01RLR : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195)]
def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨38973644610853120,[2, 9, 1, 4, 10, 0]⟩,.terminal⟩,⟨⟨14834511686960128,[0, 2, 9, 1, 4]⟩,.terminal⟩,⟨⟨18249437740114688,[0, 2, 12, 9, 3, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR01RR : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(5439393586742556,8159090380113834),(-4305441243766195,0)]
def ruleR01RR : FullHigh.Rule := .corner [⟨⟨38973644610853120,[2, 9, 1, 4, 10, 0]⟩,.terminal⟩,⟨⟨14834511686960128,[0, 2, 9, 1, 4]⟩,.terminal⟩,⟨⟨18249437740114688,[0, 2, 12, 9, 3, 4]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR02 : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]
def boxR02L : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR02R : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨16464717952899072,[0, 2, 9, 1, 4]⟩,.terminal⟩,⟨⟨35407169054229504,[2, 9, 1, 4, 10, 0]⟩,.terminal⟩,⟨⟨20185707030799360,[0, 2, 9, 3, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)
def boxR03 : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]
def boxR03L : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 8, 9, 1, 5, 10]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done
def boxR03R : Box := [(66026219018932111,70742377520284405),(311266461089251372,325414936593308252),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨16464717952899072,[0, 2, 9, 1, 4]⟩,.terminal⟩,⟨⟨35407169054229504,[2, 9, 1, 4, 10, 0]⟩,.terminal⟩,⟨⟨20185707030799360,[0, 2, 9, 3, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)
def boxR04 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]
def boxR04L : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 1]⟩,.terminal⟩] .done
def boxR04R : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨16464717952899072,[0, 2, 9, 1, 4]⟩,.terminal⟩,⟨⟨35407169054229504,[2, 9, 1, 4, 10, 0]⟩,.terminal⟩,⟨⟨20185707030799360,[0, 2, 9, 3, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)
def boxR05 : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]
def boxR05L : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(-17221764975064777,-12916323731298583),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 9, 1, 5, 10]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR05R : Box := [(66026219018932111,70742377520284405),(325414936593308252,339563412097365133),(222838489188895868,226375608064910089),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(16318180760227669,21757574346970226),(-17221764975064777,-8610882487532389),(6799241983428195,8159090380113834),(-6458161865649292,-4305441243766195)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨16464717952899072,[0, 2, 9, 1, 4]⟩,.terminal⟩,⟨⟨35407169054229504,[2, 9, 1, 4, 10, 0]⟩,.terminal⟩,⟨⟨20185707030799360,[0, 2, 9, 3, 4]⟩,.terminal⟩] (.branch (0,3) .done .done)
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLL,boxR00LLL),(ruleR00LLR,boxR00LLR),(ruleR00LR,boxR00LR),(ruleR00RLL,boxR00RLL),(ruleR00RLR,boxR00RLR),(ruleR00RR,boxR00RR),(ruleR01LLL,boxR01LLL),(ruleR01LLR,boxR01LLR),(ruleR01LR,boxR01LR),(ruleR01RLL,boxR01RLL),(ruleR01RLR,boxR01RLR),(ruleR01RR,boxR01RR),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03L,boxR03L),(ruleR03R,boxR03R),(ruleR04L,boxR04L),(ruleR04R,boxR04R),(ruleR05L,boxR05L),(ruleR05R,boxR05R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((753,1883,0,0),boxR00),((753,1883,1,0),boxR01),((753,1890,0,0),boxR02),((753,1890,1,0),boxR03),((753,1890,2,0),boxR04),((753,1890,3,0),boxR05)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart hybridView 753 batchLook_hybridView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 753 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)
theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 4 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)
theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 4 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (753,1883,0,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)
theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 4 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right
theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 8 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)
theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)
theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 4 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right
theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (753,1883,1,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (753,1890,0,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (753,1890,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (753,1890,2,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 19 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (753,1890,3,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
end FifthStrict.CloudMiddle.Native3P0753B008
