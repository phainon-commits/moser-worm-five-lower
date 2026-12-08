import Cloud.Middle.SnapshotCoverage
import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0302B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,1179039625338073),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,0),(9149062643003162,9687242798473936),(3399620991714097,4079545190056917),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]
def boxR00L : Box := [(0,589519812669036),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,0),(9149062643003162,9687242798473936),(3399620991714097,4079545190056917),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]
def boxR00LL : Box := [(0,589519812669036),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,0),(9149062643003162,9687242798473936),(3399620991714097,3739583090885507),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]
def boxR00LLL : Box := [(0,589519812669036),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,-339962099171410),(9149062643003162,9687242798473936),(3399620991714097,3739583090885507),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]
def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩] .done
def boxR00LLR : Box := [(0,589519812669036),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-339962099171410,0),(9149062643003162,9687242798473936),(3399620991714097,3739583090885507),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]
def boxR00LLRL : Box := [(0,589519812669036),(121146321503487039,122030601222490594),(10611356628042660,12379916066049770),(-339962099171410,0),(9149062643003162,9687242798473936),(3399620991714097,3739583090885507),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]
def boxR00LLRLL : Box := [(0,294759906334518),(121146321503487039,122030601222490594),(10611356628042660,12379916066049770),(-339962099171410,0),(9149062643003162,9687242798473936),(3399620991714097,3739583090885507),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]
def boxR00LLRLLL : Box := [(0,294759906334518),(121146321503487039,122030601222490594),(10611356628042660,12379916066049770),(-339962099171410,0),(9149062643003162,9687242798473936),(3399620991714097,3569602041299802),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]
def boxR00LLRLLLL : Box := [(0,294759906334518),(121146321503487039,122030601222490594),(10611356628042660,12379916066049770),(-339962099171410,0),(9149062643003162,9687242798473936),(3399620991714097,3569602041299802),(10763603109415485,11032693187150872),(-1359848396685640,0),(3229080932824645,4305441243766194)]
def ruleR00LLRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩] .done
def boxR00LLRLLLR : Box := [(0,294759906334518),(121146321503487039,122030601222490594),(10611356628042660,12379916066049770),(-339962099171410,0),(9149062643003162,9687242798473936),(3399620991714097,3569602041299802),(11032693187150872,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]
def boxR00LLRLLLRL : Box := [(0,294759906334518),(121146321503487039,122030601222490594),(10611356628042660,12379916066049770),(-339962099171410,0),(9149062643003162,9687242798473936),(3399620991714097,3569602041299802),(11032693187150872,11301783264886259),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194)]
def ruleR00LLRLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR00LLRLLLRR : Box := [(0,294759906334518),(121146321503487039,122030601222490594),(10611356628042660,12379916066049770),(-339962099171410,0),(9149062643003162,9687242798473936),(3399620991714097,3569602041299802),(11032693187150872,11301783264886259),(-679924198342820,0),(3229080932824645,4305441243766194)]
def ruleR00LLRLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done
def boxR00LLRLLR : Box := [(0,294759906334518),(121146321503487039,122030601222490594),(10611356628042660,12379916066049770),(-339962099171410,0),(9149062643003162,9687242798473936),(3569602041299802,3739583090885507),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]
def ruleR00LLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩] .done
def boxR00LLRLR : Box := [(294759906334518,589519812669036),(121146321503487039,122030601222490594),(10611356628042660,12379916066049770),(-339962099171410,0),(9149062643003162,9687242798473936),(3399620991714097,3739583090885507),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]
def ruleR00LLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩] .done
def boxR00LLRR : Box := [(0,589519812669036),(121146321503487039,122030601222490594),(12379916066049770,14148475504056880),(-339962099171410,0),(9149062643003162,9687242798473936),(3399620991714097,3739583090885507),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]
def ruleR00LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done
def boxR00LR : Box := [(0,589519812669036),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,0),(9149062643003162,9687242798473936),(3739583090885507,4079545190056917),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]
def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩] .done
def boxR00R : Box := [(589519812669036,1179039625338073),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,0),(9149062643003162,9687242798473936),(3399620991714097,4079545190056917),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]
def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩] .done
def boxR01 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-679924198342820,0),(9149062643003162,9687242798473936),(4079545190056917,4759469388399736),(10763603109415485,11301783264886259),(-2719696793371279,0),(2611206519499803,4305441243766194)]
def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.rotate 7 .terminal)⟩] .done
def boxR02 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(9687242798473936,10622862378468426),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(3426381110483955,4305441243766194)]
def ruleR02 : FullHigh.Rule := .corner [⟨⟨38095781720604416,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨33961812317323520,[4, 0, 2, 3, 1, 6]⟩,.terminal⟩] .done
def boxR03 : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,0),(9687242798473936,10297083510639491),(4079545190056917,5438536101373506),(11839963420357033,12916323731298582),(-2719696793371279,-255724474905262),(3698227030903323,4305441243766194)]
def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR04 : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-1359848396685640,0),(9239946724635379,10267288416080748),(1359848396685639,2719696793371278),(10763603109415485,12438854260532584),(-5439393586742557,-2719696793371279),(3382172335389806,4305441243766194)]
def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done
def boxR05 : Box := [(2358079250676146,3537118876014219),(121588461362988816,122030601222490594),(7074237752028440,8842797190035550),(-339962099171410,0),(10898148148283178,11032693187150872),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-1359848396685640,-679924198342820),(2252162983959199,3229080932824645)]
def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done
def boxR06 : Box := [(3537118876014219,3831878782348737),(122030601222490594,122914880941494149),(5305678314021330,7074237752028440),(-679924198342820,0),(10763603109415485,11032693187150872),(1359848396685639,2412960946206717),(11301783264886259,11839963420357033),(-1359848396685640,0),(2643001932869039,3229080932824645)]
def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done
def boxR07 : Box := [(2358079250676146,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(10763603109415485,11523717051643376),(1359848396685639,2719696793371278),(11839963420357033,12916323731298582),(-4453271721390646,-2719696793371279),(2152720621883097,3962666151231533)]
def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done
private def batchRules : List (FullHigh.Rule × Box) := [(ruleR00LLL,boxR00LLL),(ruleR00LLRLLLL,boxR00LLRLLLL),(ruleR00LLRLLLRL,boxR00LLRLLLRL),(ruleR00LLRLLLRR,boxR00LLRLLLRR),(ruleR00LLRLLR,boxR00LLRLLR),(ruleR00LLRLR,boxR00LLRLR),(ruleR00LLRR,boxR00LLRR),(ruleR00LR,boxR00LR),(ruleR00R,boxR00R),(ruleR01,boxR01),(ruleR02,boxR02),(ruleR03,boxR03),(ruleR04,boxR04),(ruleR05,boxR05),(ruleR06,boxR06),(ruleR07,boxR07)]
private def batchLook_stationaryView : List (Later.SourceId × Box) := [((302,794,1,0),boxR00),((302,822,0,0),boxR01),((302,902,2,0),boxR02),((302,981,1,0),boxR03),((302,1006,1,0),boxR04),((302,1260,1,0),boxR05),((302,1270,0,0),boxR06),((302,1327,1,0),boxR07)]
private theorem batchAll : (CloudMiddle.checkRules batchRules && CloudMiddle.checkLookupPart stationaryView 302 batchLook_stationaryView) = true := by native_decide
private theorem batchRulesOK : CloudMiddle.checkRules batchRules = true := (Bool.and_eq_true_iff.mp batchAll).1
private theorem batchLookOK_stationaryView : CloudMiddle.checkLookupPart stationaryView 302 batchLook_stationaryView = true := (Bool.and_eq_true_iff.mp batchAll).2
theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 0 rfl
theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit
theorem geometryR00LLRLLLL : EfficientHigh.check ruleR00LLRLLLL boxR00LLRLLLL = true := CloudMiddle.rule_of_checkRules batchRulesOK 1 rfl
theorem areaR00LLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRLLLL boxR00LLRLLLL).symm.trans geometryR00LLRLLLL) hit
theorem geometryR00LLRLLLRL : EfficientHigh.check ruleR00LLRLLLRL boxR00LLRLLLRL = true := CloudMiddle.rule_of_checkRules batchRulesOK 2 rfl
theorem areaR00LLRLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRLLLRL boxR00LLRLLLRL).symm.trans geometryR00LLRLLLRL) hit
theorem geometryR00LLRLLLRR : EfficientHigh.check ruleR00LLRLLLRR boxR00LLRLLLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 3 rfl
theorem areaR00LLRLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRLLLRR boxR00LLRLLLRR).symm.trans geometryR00LLRLLLRR) hit
theorem areaR00LLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLRLLLR 7 hit with left | right
  · exact areaR00LLRLLLRL p w left
  · exact areaR00LLRLLLRR p w right
theorem areaR00LLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLRLLL 6 hit with left | right
  · exact areaR00LLRLLLL p w left
  · exact areaR00LLRLLLR p w right
theorem geometryR00LLRLLR : EfficientHigh.check ruleR00LLRLLR boxR00LLRLLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 4 rfl
theorem areaR00LLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRLLR boxR00LLRLLR).symm.trans geometryR00LLRLLR) hit
theorem areaR00LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLRLL 5 hit with left | right
  · exact areaR00LLRLLL p w left
  · exact areaR00LLRLLR p w right
theorem geometryR00LLRLR : EfficientHigh.check ruleR00LLRLR boxR00LLRLR = true := CloudMiddle.rule_of_checkRules batchRulesOK 5 rfl
theorem areaR00LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRLR boxR00LLRLR).symm.trans geometryR00LLRLR) hit
theorem areaR00LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLRL 0 hit with left | right
  · exact areaR00LLRLL p w left
  · exact areaR00LLRLR p w right
theorem geometryR00LLRR : EfficientHigh.check ruleR00LLRR boxR00LLRR = true := CloudMiddle.rule_of_checkRules batchRulesOK 6 rfl
theorem areaR00LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRR boxR00LLRR).symm.trans geometryR00LLRR) hit
theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLR 2 hit with left | right
  · exact areaR00LLRL p w left
  · exact areaR00LLRR p w right
theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 3 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right
theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := CloudMiddle.rule_of_checkRules batchRulesOK 7 rfl
theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit
theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right
theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := CloudMiddle.rule_of_checkRules batchRulesOK 8 rfl
theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit
theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right
theorem source_R00 : stationaryView.lookup (302,794,1,0) = some boxR00 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 0 rfl
theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := CloudMiddle.rule_of_checkRules batchRulesOK 9 rfl
theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit
theorem source_R01 : stationaryView.lookup (302,822,0,0) = some boxR01 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 1 rfl
theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := CloudMiddle.rule_of_checkRules batchRulesOK 10 rfl
theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit
theorem source_R02 : stationaryView.lookup (302,902,2,0) = some boxR02 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 2 rfl
theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := CloudMiddle.rule_of_checkRules batchRulesOK 11 rfl
theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit
theorem source_R03 : stationaryView.lookup (302,981,1,0) = some boxR03 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 3 rfl
theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := CloudMiddle.rule_of_checkRules batchRulesOK 12 rfl
theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit
theorem source_R04 : stationaryView.lookup (302,1006,1,0) = some boxR04 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 4 rfl
theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := CloudMiddle.rule_of_checkRules batchRulesOK 13 rfl
theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit
theorem source_R05 : stationaryView.lookup (302,1260,1,0) = some boxR05 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 5 rfl
theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := CloudMiddle.rule_of_checkRules batchRulesOK 14 rfl
theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit
theorem source_R06 : stationaryView.lookup (302,1270,0,0) = some boxR06 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 6 rfl
theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := CloudMiddle.rule_of_checkRules batchRulesOK 15 rfl
theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit
theorem source_R07 : stationaryView.lookup (302,1327,1,0) = some boxR07 := CloudMiddle.lookup_of_checkPart batchLookOK_stationaryView 7 rfl
end FifthStrict.CloudMiddle.LateFirstP0302B001
