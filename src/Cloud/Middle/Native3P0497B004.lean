import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0497B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(222838489188895868,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]
def boxR00L : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(222838489188895868,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-2152720621883098,-1076360310941549)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 1, 3, 4, 10]⟩,.terminal⟩] .done
def boxR00R : Box := [(70742377520284405,75458536021636699),(212227132560853208,226375608064910089),(222838489188895868,226375608064910089),(10878787173485113,12238635570170752),(-6458161865649292,-4305441243766195),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-2152720621883098,-1076360310941549)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 8, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR01 : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(222838489188895868,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def boxR01L : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(222838489188895868,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 12, 9, 1, 3, 4, 10]⟩,(.cut 0 5 true (.side 7 true) (.cut 0 3 true (.side 7 true) .terminal .terminal) (.cut 3 5 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR01R : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(222838489188895868,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 12, 9, 1, 3, 6, 10]⟩,(.cut 0 5 true (.side 7 true) (.cut 1 4 true (.side 8 true) .terminal .terminal) (.cut 3 5 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR02 : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(222838489188895868,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def boxR02L : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(222838489188895868,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 12, 9, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 3 5 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR02R : Box := [(66026219018932111,70742377520284405),(198078657056796327,212227132560853208),(222838489188895868,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 12, 9, 1, 6, 10]⟩,.terminal⟩] .done
def boxR03 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(222838489188895868,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def boxR03L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(222838489188895868,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 12, 9, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 3 5 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR03R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(222838489188895868,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 12, 9, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 3 5 true (.side 10 true) .terminal .terminal))⟩] (.branch (1,1) .done (.branch (1,0) .done (.branch (0,1) (.branch (1,3) (.branch (2,0) (.branch (2,3) .done .done) .done) .done) .done)))
def boxR04 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(222838489188895868,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def boxR04L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(222838489188895868,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 12, 9, 1, 3, 4, 10]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 3 5 true (.side 10 true) .terminal .terminal))⟩] .done
def boxR04R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(222838489188895868,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def boxR04RL : Box := [(66026219018932111,70742377520284405),(212227132560853208,219301370312881648),(222838489188895868,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def boxR04RLL : Box := [(66026219018932111,70742377520284405),(212227132560853208,219301370312881648),(222838489188895868,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def boxR04RLR : Box := [(66026219018932111,70742377520284405),(212227132560853208,219301370312881648),(222838489188895868,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def boxR04RR : Box := [(66026219018932111,70742377520284405),(219301370312881648,226375608064910089),(222838489188895868,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def boxR04RRL : Box := [(66026219018932111,70742377520284405),(219301370312881648,226375608064910089),(222838489188895868,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def boxR04RRR : Box := [(66026219018932111,70742377520284405),(219301370312881648,226375608064910089),(222838489188895868,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549)]
def boxR05 : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(222838489188895868,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-17221764975064777,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def boxR05L : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(222838489188895868,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-17221764975064777,-12916323731298583),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 9, 1, 3, 4, 10]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR05R : Box := [(66026219018932111,70742377520284405),(212227132560853208,226375608064910089),(222838489188895868,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-2152720621883098,0)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨67252423315715328,[2, 12, 1, 3, 4, 10, 0]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨3078379111803904,[0, 2, 8, 1, 10]⟩,.terminal⟩,⟨⟨1291521901079296,[0, 2, 12, 1, 6, 10]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨435269709329408,[0, 8, 1, 6, 10]⟩,.terminal⟩] (.branch (2,0) (.branch (2,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done)) .done)
def boxR06 : Box := [(70742377520284405,73100456770960552),(212227132560853208,226375608064910089),(224607048626902978,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]
def boxR06L : Box := [(70742377520284405,73100456770960552),(212227132560853208,219301370312881648),(224607048626902978,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 3, 6, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (1,1) (.branch (0,0) .done (.branch (0,1) .done (.branch (2,1) (.branch (2,3) .done (.branch (1,3) .done .done)) .done))) .done) .done)
def boxR06R : Box := [(70742377520284405,73100456770960552),(219301370312881648,226375608064910089),(224607048626902978,226375608064910089),(13598483966856391,16318180760227669),(-8610882487532389,-6458161865649292),(10878787173485113,16318180760227669),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-2152720621883098,-1076360310941549)]
def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 3, 10]⟩,(.rotate 3 .terminal)⟩] .done
def boxR07 : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(212227132560853208,226375608064910089),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]
def boxR07L : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(212227132560853208,219301370312881648),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]
def boxR07LL : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(212227132560853208,219301370312881648),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]
def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 7, 2, 8, 9, 3, 6]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done
def boxR07LR : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(212227132560853208,219301370312881648),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]
def boxR07LRL : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(212227132560853208,219301370312881648),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389)]
def boxR07LRR : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(212227132560853208,219301370312881648),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389)]
def boxR07R : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(219301370312881648,226375608064910089),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(16318180760227669,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]
def boxR07RL : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(219301370312881648,226375608064910089),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]
def boxR07RLL : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(219301370312881648,226375608064910089),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389)]
def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 8, 3, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR07RLR : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(219301370312881648,226375608064910089),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(16318180760227669,19037877553598947),(-12916323731298583,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389)]
def boxR07RR : Box := [(73100456770960552,75458536021636699),(219301370312881648,226375608064910089),(219301370312881648,226375608064910089),(24477271140341504,25157195338684323),(-8610882487532389,-7534522176590841),(19037877553598947,21757574346970226),(-12916323731298583,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389)]
def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 11, 2, 8, 3, 6]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00R,boxR00R),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03L,boxR03L),(ruleR03R,boxR03R),(ruleR04L,boxR04L),(ruleR05L,boxR05L),(ruleR05R,boxR05R),(ruleR06L,boxR06L),(ruleR06R,boxR06R),(ruleR07LL,boxR07LL),(ruleR07RLL,boxR07RLL),(ruleR07RR,boxR07RR)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((497,2689,2,0),boxR00),((497,2733,0,0),boxR01),((497,2733,1,0),boxR02),((497,2733,2,0),boxR03),((497,2733,3,0),boxR04),((497,2735,1,0),boxR05),((497,2761,0,0),boxR06),((497,3159,0,0),boxR07)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((497,2733,0,0),boxR04RLL),((497,2733,1,0),boxR04RLR),((497,2733,2,0),boxR04RRL),((497,2733,3,0),boxR04RRR),((497,3159,0,0),boxR07LRL),((497,3159,1,0),boxR07LRR),((497,3159,2,0),boxR07RLR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 497 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 497 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 497 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 497 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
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
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (497,2689,2,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR01 6 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (497,2733,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (497,2733,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (497,2733,2,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)
theorem exactR04RLL : native3View.lookup (497,2733,0,0) = some boxR04RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(497,2733,0,0),boxR04RLL,exactR04RLL,hit⟩
theorem exactR04RLR : native3View.lookup (497,2733,1,0) = some boxR04RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(497,2733,1,0),boxR04RLR,exactR04RLR,hit⟩
theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right
theorem exactR04RRL : native3View.lookup (497,2733,2,0) = some boxR04RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(497,2733,2,0),boxR04RRL,exactR04RRL,hit⟩
theorem exactR04RRR : native3View.lookup (497,2733,3,0) = some boxR04RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 3 rfl
theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(497,2733,3,0),boxR04RRR,exactR04RRR,hit⟩
theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 5 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (497,2733,3,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (497,2735,1,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)
theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 1 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : hybridView.lookup (497,2761,0,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 6 rfl
theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)
theorem exactR07LRL : native3View.lookup (497,3159,0,0) = some boxR07LRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 4 rfl
theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(497,3159,0,0),boxR07LRL,exactR07LRL,hit⟩
theorem exactR07LRR : native3View.lookup (497,3159,1,0) = some boxR07LRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 5 rfl
theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(497,3159,1,0),boxR07LRR,exactR07LRR,hit⟩
theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 7 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right
theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right
theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)
theorem exactR07RLR : native3View.lookup (497,3159,2,0) = some boxR07RLR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 6 rfl
theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(497,3159,2,0),boxR07RLR,exactR07RLR,hit⟩
theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 7 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right
theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)
theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right
theorem source_R07 : hybridView.lookup (497,3159,0,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 7 rfl
end FifthStrict.CloudMiddle.Native3P0497B004
