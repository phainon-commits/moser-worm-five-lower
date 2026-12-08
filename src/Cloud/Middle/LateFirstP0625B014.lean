import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0625B014
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(61310060517579817,66026219018932111),(332489174345336692,339563412097365133),(7074237752028440,10611356628042660),(19037877553598947,21757574346970226),(-8180959499616376,-6458161865649292),(5439393586742556,10878787173485113),(-8610882487532389,-5633830195614799),(5439393586742556,8159090380113834),(-2152720621883098,0)]
def ruleR00 : FullHigh.Rule := .corner [⟨⟨29315423460276736,[0, 2, 3, 4]⟩,.terminal⟩,⟨⟨42742170577651200,[0, 6, 2, 3, 5]⟩,.terminal⟩] .done
def boxR01 : Box := [(67794778456939221,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(12238635570170752,13598483966856391),(-12916323731298583,-11293531229217036),(5439393586742556,5779355685913965),(-1076360310941549,-807270233206162)]
def boxR01L : Box := [(67794778456939221,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(12238635570170752,13598483966856391),(-12916323731298583,-11293531229217036),(5439393586742556,5609374636328260),(-1076360310941549,-807270233206162)]
def boxR01LL : Box := [(67794778456939221,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-8610882487532389,-6458161865649292),(12238635570170752,13598483966856391),(-12916323731298583,-11293531229217036),(5439393586742556,5609374636328260),(-1076360310941549,-807270233206162)]
def ruleR01LL : FullHigh.Rule := .corner [⟨⟨35112494923270144,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨36945099114657792,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done
def boxR01LR : Box := [(67794778456939221,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16998104958570488,17678029156913308),(-8610882487532389,-6458161865649292),(12238635570170752,13598483966856391),(-12916323731298583,-11293531229217036),(5439393586742556,5609374636328260),(-1076360310941549,-807270233206162)]
def boxR01LRL : Box := [(67794778456939221,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(12238635570170752,13598483966856391),(-12916323731298583,-11293531229217036),(5439393586742556,5609374636328260),(-1076360310941549,-807270233206162)]
def ruleR01LRL : FullHigh.Rule := .corner [⟨⟨35112494923270144,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨36945099114657792,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done
def boxR01LRR : Box := [(67794778456939221,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(12238635570170752,13598483966856391),(-12916323731298583,-11293531229217036),(5439393586742556,5609374636328260),(-1076360310941549,-807270233206162)]
def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 8, 1, 11, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR01R : Box := [(67794778456939221,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(12238635570170752,13598483966856391),(-12916323731298583,-11293531229217036),(5609374636328260,5779355685913965),(-1076360310941549,-807270233206162)]
def ruleR01R : FullHigh.Rule := .corner [⟨⟨35112494923270144,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨36945099114657792,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done
def boxR02 : Box := [(67794778456939221,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,5779355685913965),(-1076360310941549,-807270233206162)]
def boxR02L : Box := [(67794778456939221,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,5609374636328260),(-1076360310941549,-807270233206162)]
def boxR02LL : Box := [(67794778456939221,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,16998104958570488),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,5609374636328260),(-1076360310941549,-807270233206162)]
def ruleR02LL : FullHigh.Rule := .corner [⟨⟨35112494923270144,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨36945099114657792,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done
def boxR02LR : Box := [(67794778456939221,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16998104958570488,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,5609374636328260),(-1076360310941549,-807270233206162)]
def boxR02LRL : Box := [(67794778456939221,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16998104958570488,17678029156913308),(-8610882487532389,-7534522176590841),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,5609374636328260),(-1076360310941549,-807270233206162)]
def ruleR02LRL : FullHigh.Rule := .corner [⟨⟨35112494923270144,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨36945099114657792,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done
def boxR02LRR : Box := [(67794778456939221,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16998104958570488,17678029156913308),(-7534522176590841,-6458161865649292),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5439393586742556,5609374636328260),(-1076360310941549,-807270233206162)]
def ruleR02LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4, 12]⟩,(.cut 0 5 true (.side 6 true) (.cut 1 4 true (.side 2 true) .terminal .terminal) (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done
def boxR02R : Box := [(67794778456939221,68384298269608258),(314803579965265592,318340698841279812),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-8610882487532389,-6458161865649292),(10878787173485113,12238635570170752),(-12916323731298583,-10763603109415486),(5609374636328260,5779355685913965),(-1076360310941549,-807270233206162)]
def ruleR02R : FullHigh.Rule := .corner [⟨⟨35112494923270144,[2, 10, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨36945099114657792,[0, 2, 10, 11, 4]⟩,.terminal⟩] .done
def boxR03 : Box := [(67205258644270184,68384298269608258),(311266461089251372,314803579965265592),(7074237752028440,10611356628042660),(16318180760227669,17678029156913308),(-6458161865649292,-5381801554707744),(10878787173485113,13598483966856391),(-12302532101251930,-10763603109415486),(5439393586742556,6119317785085375),(-1076360310941549,-538180155470775)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 11, 5]⟩,.terminal⟩] .done
def boxR04 : Box := [(73100456770960552,75458536021636699),(318340698841279812,325414936593308252),(14148475504056880,17685594380071100),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(16318180760227669,21757574346970226),(-12916323731298583,-10321294862236233),(8159090380113834,9518938776799473),(-2152720621883098,0)]
def boxR04L : Box := [(73100456770960552,75458536021636699),(318340698841279812,325414936593308252),(14148475504056880,15917034942063990),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(16318180760227669,21757574346970226),(-12916323731298583,-10321294862236233),(8159090380113834,9518938776799473),(-2152720621883098,0)]
def boxR04LL : Box := [(73100456770960552,75458536021636699),(318340698841279812,325414936593308252),(14148475504056880,15917034942063990),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(16318180760227669,21757574346970226),(-12916323731298583,-10321294862236233),(8159090380113834,8839014578456653),(-2152720621883098,0)]
def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 8, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (1,1) (.branch (0,1) .done .done) .done) .done)
def boxR04LR : Box := [(73100456770960552,75458536021636699),(318340698841279812,325414936593308252),(14148475504056880,15917034942063990),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(16318180760227669,21757574346970226),(-12916323731298583,-10321294862236233),(8839014578456653,9518938776799473),(-2152720621883098,0)]
def ruleR04LR : FullHigh.Rule := .corner [⟨⟨48337903235911936,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨17003459807306496,[10, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨6716230994709504,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done
def boxR04R : Box := [(73100456770960552,75458536021636699),(318340698841279812,325414936593308252),(15917034942063990,17685594380071100),(19037877553598947,21757574346970226),(-8610882487532389,-6458161865649292),(16318180760227669,21757574346970226),(-12916323731298583,-10321294862236233),(8159090380113834,9518938776799473),(-2152720621883098,0)]
def ruleR04R : FullHigh.Rule := .corner [⟨⟨48337903235911936,[0, 2, 10, 11, 4]⟩,.terminal⟩,⟨⟨17003459807306496,[10, 11, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨6716230994709504,[0, 9, 2, 10, 11]⟩,.terminal⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00,boxR00),(ruleR01LL,boxR01LL),(ruleR01LRL,boxR01LRL),(ruleR01LRR,boxR01LRR),(ruleR01R,boxR01R),(ruleR02LL,boxR02LL),(ruleR02LRL,boxR02LRL),(ruleR02LRR,boxR02LRR),(ruleR02R,boxR02R),(ruleR03,boxR03),(ruleR04LL,boxR04LL),(ruleR04LR,boxR04LR),(ruleR04R,boxR04R)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((625,9904,2,0),boxR00),((625,10678,0,0),boxR01),((625,10678,1,0),boxR02),((625,10849,1,0),boxR03),((625,11524,0,0),boxR04)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 625 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 625 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit
theorem source_R00 : stationaryView.lookup (625,9904,2,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit
theorem geometryR01LRL : EfficientHigh.check ruleR01LRL boxR01LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRL boxR01LRL).symm.trans geometryR01LRL) hit
theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit
theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 4 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right
theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right
theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 7 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right
theorem source_R01 : stationaryView.lookup (625,10678,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit
theorem geometryR02LRL : EfficientHigh.check ruleR02LRL boxR02LRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR02LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRL boxR02LRL).symm.trans geometryR02LRL) hit
theorem geometryR02LRR : EfficientHigh.check ruleR02LRR boxR02LRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR02LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LRR boxR02LRR).symm.trans geometryR02LRR) hit
theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LR 4 hit with left | right
  · exact areaR02LRL p w left
  · exact areaR02LRR p w right
theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right
theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right
theorem source_R02 : stationaryView.lookup (625,10678,1,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (625,10849,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit
theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit
theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 7 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right
theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right
theorem source_R04 : stationaryView.lookup (625,11524,0,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
end FifthStrict.CloudMiddle.LateFirstP0625B014
