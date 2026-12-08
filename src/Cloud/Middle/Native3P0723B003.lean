import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0723B003
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR00L : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,10878787173485113),(2152720621883097,4305441243766194)]
def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 2, 12, 9, 3, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,3) (.branch (2,0) (.branch (1,0) .done (.branch (0,0) (.branch (2,3) .done (.branch (0,1) .done .done)) .done)) .done) .done))
def boxR00R : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR00RL : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR00RLL : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR00RLR : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 3, 10]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,0) .done .done))
def boxR00RR : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,21757574346970226),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR00RRL : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(10878787173485113,16318180760227669),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR00RRR : Box := [(56593902016227524,75458536021636699),(332489174345336692,339563412097365133),(219301370312881648,222838489188895868),(16318180760227669,21757574346970226),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(0,10878787173485113),(2152720621883097,4305441243766194)]
def boxR01 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,8610882487532388)]
def boxR01L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,4305441243766194)]
def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 3, 4, 10]⟩,(.rotate 2 .terminal)⟩] .done
def boxR01R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 10]⟩,.terminal⟩] .done
def boxR02 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,8610882487532388)]
def boxR02L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,4305441243766194)]
def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 9, 3, 4, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 2 true (.side 9 true) .terminal .terminal))⟩] .done
def boxR02R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 12, 9, 10]⟩,(.rotate 6 .terminal)⟩] .done
def boxR03 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(5439393586742556,10878787173485113),(0,8610882487532388)]
def boxR03L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(5439393586742556,10878787173485113),(0,4305441243766194)]
def boxR03LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(5439393586742556,10878787173485113),(0,4305441243766194)]
def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 3, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR03LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-2719696793371279,0),(-4305441243766195,0),(5439393586742556,10878787173485113),(0,4305441243766194)]
def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 8, 5, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR03R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(2719696793371278,4079545190056917),(-3229080932824647,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388)]
def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 9, 10]⟩,.terminal⟩] .done
def boxR04 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(5439393586742556,10878787173485113),(0,8610882487532388)]
def boxR04L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,8610882487532388)]
def boxR04LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,4305441243766194)]
def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 3, 4, 10]⟩,(.rotate 2 .terminal)⟩] .done
def boxR04LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 10]⟩,.terminal⟩] .done
def boxR04R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(5439393586742556,10878787173485113),(0,8610882487532388)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 5]⟩,(.rotate 3 .terminal)⟩] .done
def boxR05 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(5439393586742556,10878787173485113),(0,8610882487532388)]
def boxR05L : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,8610882487532388)]
def boxR05LL : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(0,4305441243766194)]
def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 3, 4, 10]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩] .done
def boxR05LR : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(5439393586742556,10878787173485113),(4305441243766194,8610882487532388)]
def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 10]⟩,(.rotate 3 .terminal)⟩] .done
def boxR05R : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(8159090380113834,9518938776799473),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(5439393586742556,10878787173485113),(0,8610882487532388)]
def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 12, 9, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)
def boxR06 : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(0,5439393586742556),(0,8610882487532388)]
def boxR06L : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,8610882487532388)]
def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 4, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR06R : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(0,5439393586742556),(0,8610882487532388)]
def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 9, 4, 5, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,0) .done (.branch (2,0) (.branch (1,1) .done (.branch (0,3) .done (.branch (0,0) (.branch (1,3) .done .done) .done))) .done)) .done)
def boxR07 : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,0),(0,5439393586742556),(0,8610882487532388)]
def boxR07L : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,5439393586742556),(0,8610882487532388)]
def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4, 10]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (1,0) .done (.branch (0,3) .done .done))) .done)
def boxR07R : Box := [(56593902016227524,66026219018932111),(332489174345336692,339563412097365133),(219301370312881648,226375608064910089),(9518938776799473,10878787173485113),(-4305441243766195,-2152720621883098),(-5439393586742557,0),(-4305441243766195,0),(0,5439393586742556),(0,8610882487532388)]
def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 9, 8, 4, 5, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] (.branch (2,1) (.branch (1,0) .done .done) .done)
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00L,boxR00L),(ruleR00RLR,boxR00RLR),(ruleR01L,boxR01L),(ruleR01R,boxR01R),(ruleR02L,boxR02L),(ruleR02R,boxR02R),(ruleR03LL,boxR03LL),(ruleR03LR,boxR03LR),(ruleR03R,boxR03R),(ruleR04LL,boxR04LL),(ruleR04LR,boxR04LR),(ruleR04R,boxR04R),(ruleR05LL,boxR05LL),(ruleR05LR,boxR05LR),(ruleR05R,boxR05R),(ruleR06L,boxR06L),(ruleR06R,boxR06R),(ruleR07L,boxR07L),(ruleR07R,boxR07R)]
private def batchLook_hybridView : List (Later.SourceId × Box) := [((723,712,3,0),boxR00),((723,732,0,0),boxR01),((723,732,1,0),boxR02),((723,732,2,0),boxR03),((723,746,0,0),boxR04),((723,746,1,0),boxR05),((723,747,0,0),boxR06),((723,747,1,0),boxR07)]
private def batchLook_native3View : List (Later.SourceId × Box) := [((723,712,5,0),boxR00RLL),((723,712,6,0),boxR00RRL),((723,712,7,0),boxR00RRR)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && (CloudMiddle.checkLookupPart hybridView 723 batchLook_hybridView && CloudMiddle.checkLookupPart native3View 723 batchLook_native3View)) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_hybridView : CloudMiddle.checkLookupPart hybridView 723 batchLook_hybridView = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).1
private theorem batchLookOK_native3View : CloudMiddle.checkLookupPart native3View 723 batchLook_native3View = true := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp batchAll).2).2
theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)
theorem exactR00RLL : native3View.lookup (723,712,5,0) = some boxR00RLL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 0 rfl
theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(723,712,5,0),boxR00RLL,exactR00RLL,hit⟩
theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)
theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right
theorem exactR00RRL : native3View.lookup (723,712,6,0) = some boxR00RRL := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 1 rfl
theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(723,712,6,0),boxR00RRL,exactR00RRL,hit⟩
theorem exactR00RRR : native3View.lookup (723,712,7,0) = some boxR00RRR := CloudMiddle.lookup_of_checkPart batchLookOK_native3View 2 rfl
theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(723,712,7,0),boxR00RRR,exactR00RRR,hit⟩
theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 3 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 5 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 6 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : hybridView.lookup (723,712,3,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 0 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : hybridView.lookup (723,732,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 1 rfl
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
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : hybridView.lookup (723,732,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 2 rfl
theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)
theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)
theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 5 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right
theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right
theorem source_R03 : hybridView.lookup (723,732,2,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 3 rfl
theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : hybridView.lookup (723,746,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 4 rfl
theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)
theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)
theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right
theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right
theorem source_R05 : hybridView.lookup (723,746,1,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 5 rfl
theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)
theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := CloudMiddle.rule_of_checkRules batchRulesOK 16 rfl
theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right
theorem source_R06 : hybridView.lookup (723,747,0,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 6 rfl
theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := CloudMiddle.rule_of_checkRules batchRulesOK 17 rfl
theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)
theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := CloudMiddle.rule_of_checkRules batchRulesOK 18 rfl
theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right
theorem source_R07 : hybridView.lookup (723,747,1,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_hybridView 7 rfl
end FifthStrict.CloudMiddle.Native3P0723B003
