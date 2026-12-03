import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0880B015
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def boxR00L : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(0,2719696793371278),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 4]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def boxR00RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(6799241983428195,8159090380113834),(-10763603109415486,-9687242798473938),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (880,5239,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def boxR01L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def boxR01RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(0,2719696793371278),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 8, 4]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(6799241983428195,8159090380113834),(-9687242798473938,-8610882487532389),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 5 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (880,5242,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def boxR02L : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def boxR02RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def boxR02RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

theorem exactR02RLL : native3View.lookup (880,5260,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,5260,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR02RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RLR : EfficientHigh.check ruleR02RLR boxR02RLR = true := by decide +kernel

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLR boxR02RLR).symm.trans geometryR02RLR) hit)

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 1 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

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
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (880,5260,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def boxR03L : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def boxR03LL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def boxR03LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,350174768725407793),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

theorem exactR03LLL : native3View.lookup (880,5260,1,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,5260,1,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,12379916066049770),(9518938776799473,10878787173485113),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-5381801554707744,-4305441243766195)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 8, 5]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (880,5260,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(0,1359848396685639),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR04L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(0,1359848396685639),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR04LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(0,1359848396685639),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 5]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(0,1359848396685639),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 5]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(7074237752028440,8842797190035550),(0,1359848396685639),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (880,5342,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(0,1359848396685639),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR05L : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(0,1359848396685639),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR05LL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(0,1359848396685639),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 11, 1, 8, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(0,1359848396685639),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 11, 1, 8, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(0,1359848396685639),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR05RL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(0,1359848396685639),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 8, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(0,1359848396685639),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 11, 1, 8, 5]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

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
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (880,5342,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(0,1359848396685639),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR06L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(0,1359848396685639),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR06LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(0,1359848396685639),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(0,1359848396685639),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(0,1359848396685639),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (880,5343,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(0,1359848396685639),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR07L : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(0,1359848396685639),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR07LL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(0,1359848396685639),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(0,1359848396685639),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 1, 8, 5]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(0,1359848396685639),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR07RL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(0,1359848396685639),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(0,1359848396685639),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (880,5343,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def boxR08L : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (880,5350,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def boxR09L : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (880,5350,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def boxR10L : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def boxR10LL : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(68384298269608258,70742377520284405),(339563412097365133,346637649849393573),(8842797190035550,10611356628042660),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 5 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (880,5352,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def boxR11L : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def boxR11LL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def boxR11RL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(8842797190035550,10611356628042660),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-5381801554707744,-4305441243766195)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 6 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (880,5352,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR12L : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨57938831454891264,[10, 1, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨5696291558936320,[0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨3817763362866688,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨2311829904698880,[10, 1, 8, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2292877756534784,[10, 1, 5, 0, 6, 2]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,0) .done .done)))

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR12RL : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨57938831454891264,[10, 1, 4, 0, 9, 2]⟩,.terminal⟩,⟨⟨5696291558936320,[0, 2, 7, 10, 1]⟩,.terminal⟩,⟨⟨3817763362866688,[0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨2311829904698880,[10, 1, 8, 0, 6, 2]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨2292877756534784,[10, 1, 5, 0, 6, 2]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,3) .done .done))

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,10611356628042660),(1359848396685639,2719696793371278),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 11, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 5 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (880,5358,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def boxR13L : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 11, 1, 8, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 4 true (.side 6 true) .terminal .terminal) (.cut 0 3 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(68384298269608258,70742377520284405),(346637649849393573,353711887601422013),(7074237752028440,8842797190035550),(4079545190056917,5439393586742556),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(4079545190056917,5439393586742556),(-5381801554707744,-4305441243766195)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 11, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (880,5374,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def boxR14L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def boxR14LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def boxR14LRL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 6 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(0,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def boxR14RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def boxR14RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def boxR14RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 6 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 5 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (880,5594,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,73100456770960552),(339563412097365133,353711887601422013),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def boxR15L : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def boxR15LL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def boxR15LLL : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

theorem exactR15LLL : native3View.lookup (880,5594,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,5594,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def ruleR15LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5]⟩,.terminal⟩] .done

theorem geometryR15LLR : EfficientHigh.check ruleR15LLR boxR15LLR = true := by decide +kernel

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LLR boxR15LLR).symm.trans geometryR15LLR) hit)

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(70742377520284405,73100456770960552),(339563412097365133,346637649849393573),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(5439393586742556,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def boxR15RL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def boxR15RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

theorem exactR15RLL : native3View.lookup (880,5594,1,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(880,5594,1,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-8610882487532389),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def boxR15RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-12916323731298583,-10763603109415486),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(70742377520284405,73100456770960552),(346637649849393573,353711887601422013),(10611356628042660,14148475504056880),(8159090380113834,9518938776799473),(-11839963420357035,-10763603109415486),(8159090380113834,10878787173485113),(-10763603109415486,-8610882487532389),(2719696793371278,4079545190056917),(-6458161865649292,-4305441243766195)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 10, 1, 8, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 5 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (880,5594,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0880B015
