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

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit

def boxR00LLR : Box := [(0,589519812669036),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-339962099171410,0),(9149062643003162,9687242798473936),(3399620991714097,3739583090885507),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR00LLRL : Box := [(0,589519812669036),(121146321503487039,122030601222490594),(10611356628042660,12379916066049770),(-339962099171410,0),(9149062643003162,9687242798473936),(3399620991714097,3739583090885507),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR00LLRLL : Box := [(0,294759906334518),(121146321503487039,122030601222490594),(10611356628042660,12379916066049770),(-339962099171410,0),(9149062643003162,9687242798473936),(3399620991714097,3739583090885507),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR00LLRLLL : Box := [(0,294759906334518),(121146321503487039,122030601222490594),(10611356628042660,12379916066049770),(-339962099171410,0),(9149062643003162,9687242798473936),(3399620991714097,3569602041299802),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR00LLRLLLL : Box := [(0,294759906334518),(121146321503487039,122030601222490594),(10611356628042660,12379916066049770),(-339962099171410,0),(9149062643003162,9687242798473936),(3399620991714097,3569602041299802),(10763603109415485,11032693187150872),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR00LLRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩] .done

theorem geometryR00LLRLLLL : EfficientHigh.check ruleR00LLRLLLL boxR00LLRLLLL = true := by decide +kernel

theorem areaR00LLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRLLLL boxR00LLRLLLL).symm.trans geometryR00LLRLLLL) hit

def boxR00LLRLLLR : Box := [(0,294759906334518),(121146321503487039,122030601222490594),(10611356628042660,12379916066049770),(-339962099171410,0),(9149062643003162,9687242798473936),(3399620991714097,3569602041299802),(11032693187150872,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR00LLRLLLRL : Box := [(0,294759906334518),(121146321503487039,122030601222490594),(10611356628042660,12379916066049770),(-339962099171410,0),(9149062643003162,9687242798473936),(3399620991714097,3569602041299802),(11032693187150872,11301783264886259),(-1359848396685640,-679924198342820),(3229080932824645,4305441243766194)]

def ruleR00LLRLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00LLRLLLRL : EfficientHigh.check ruleR00LLRLLLRL boxR00LLRLLLRL = true := by decide +kernel

theorem areaR00LLRLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRLLLRL boxR00LLRLLLRL).symm.trans geometryR00LLRLLLRL) hit

def boxR00LLRLLLRR : Box := [(0,294759906334518),(121146321503487039,122030601222490594),(10611356628042660,12379916066049770),(-339962099171410,0),(9149062643003162,9687242798473936),(3399620991714097,3569602041299802),(11032693187150872,11301783264886259),(-679924198342820,0),(3229080932824645,4305441243766194)]

def ruleR00LLRLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR00LLRLLLRR : EfficientHigh.check ruleR00LLRLLLRR boxR00LLRLLLRR = true := by decide +kernel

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

def boxR00LLRLLR : Box := [(0,294759906334518),(121146321503487039,122030601222490594),(10611356628042660,12379916066049770),(-339962099171410,0),(9149062643003162,9687242798473936),(3569602041299802,3739583090885507),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR00LLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩] .done

theorem geometryR00LLRLLR : EfficientHigh.check ruleR00LLRLLR boxR00LLRLLR = true := by decide +kernel

theorem areaR00LLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRLLR boxR00LLRLLR).symm.trans geometryR00LLRLLR) hit

theorem areaR00LLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLRLL 5 hit with left | right
  · exact areaR00LLRLLL p w left
  · exact areaR00LLRLLR p w right

def boxR00LLRLR : Box := [(294759906334518,589519812669036),(121146321503487039,122030601222490594),(10611356628042660,12379916066049770),(-339962099171410,0),(9149062643003162,9687242798473936),(3399620991714097,3739583090885507),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR00LLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩] .done

theorem geometryR00LLRLR : EfficientHigh.check ruleR00LLRLR boxR00LLRLR = true := by decide +kernel

theorem areaR00LLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLRLR boxR00LLRLR).symm.trans geometryR00LLRLR) hit

theorem areaR00LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLRL 0 hit with left | right
  · exact areaR00LLRLL p w left
  · exact areaR00LLRLR p w right

def boxR00LLRR : Box := [(0,589519812669036),(121146321503487039,122030601222490594),(12379916066049770,14148475504056880),(-339962099171410,0),(9149062643003162,9687242798473936),(3399620991714097,3739583090885507),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR00LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR00LLRR : EfficientHigh.check ruleR00LLRR boxR00LLRR = true := by decide +kernel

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

def boxR00LR : Box := [(0,589519812669036),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,0),(9149062643003162,9687242798473936),(3739583090885507,4079545190056917),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 5 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(589519812669036,1179039625338073),(121146321503487039,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,0),(9149062643003162,9687242798473936),(3399620991714097,4079545190056917),(10763603109415485,11301783264886259),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (302,794,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-679924198342820,0),(9149062643003162,9687242798473936),(4079545190056917,4759469388399736),(10763603109415485,11301783264886259),(-2719696793371279,0),(2611206519499803,4305441243766194)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 1, 11, 6, 4]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (302,822,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-2719696793371279,-1359848396685640),(9687242798473936,10622862378468426),(2719696793371278,4079545190056917),(11839963420357033,12916323731298582),(-2719696793371279,0),(3426381110483955,4305441243766194)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨38095781720604416,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩,⟨⟨33961812317323520,[4, 0, 2, 3, 1, 6]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (302,902,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(-679924198342820,0),(9687242798473936,10297083510639491),(4079545190056917,5438536101373506),(11839963420357033,12916323731298582),(-2719696793371279,-255724474905262),(3698227030903323,4305441243766194)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (302,981,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,7074237752028440),(123799160660497704,127336279536511924),(14148475504056880,21222713256085320),(-1359848396685640,0),(9239946724635379,10267288416080748),(1359848396685639,2719696793371278),(10763603109415485,12438854260532584),(-5439393586742557,-2719696793371279),(3382172335389806,4305441243766194)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (302,1006,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(2358079250676146,3537118876014219),(121588461362988816,122030601222490594),(7074237752028440,8842797190035550),(-339962099171410,0),(10898148148283178,11032693187150872),(2039772595028458,2719696793371278),(11301783264886259,11839963420357033),(-1359848396685640,-679924198342820),(2252162983959199,3229080932824645)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (302,1260,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(3537118876014219,3831878782348737),(122030601222490594,122914880941494149),(5305678314021330,7074237752028440),(-679924198342820,0),(10763603109415485,11032693187150872),(1359848396685639,2412960946206717),(11301783264886259,11839963420357033),(-1359848396685640,0),(2643001932869039,3229080932824645)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (302,1270,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(2358079250676146,4716158501352293),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-2719696793371279,-1359848396685640),(10763603109415485,11523717051643376),(1359848396685639,2719696793371278),(11839963420357033,12916323731298582),(-4453271721390646,-2719696793371279),(2152720621883097,3962666151231533)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (302,1327,1,0) = some boxR07 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0302B001
