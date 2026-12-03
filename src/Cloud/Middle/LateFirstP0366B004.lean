import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0366B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,15327515129394953),(162707468296654125,169781706048682566),(0,7074237752028440),(8159090380113834,8839014578456653),(3767261088295419,4305441243766194),(0,2719696793371278),(7218448746102872,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (366,9736,4,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,16506554754733027),(162707468296654125,169781706048682566),(0,7074237752028440),(8839014578456653,9518938776799473),(3767261088295419,4305441243766194),(0,2719696793371278),(7280837652172791,8610882487532388),(-5439393586742557,-2719696793371279),(0,2192089288385720)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (366,9740,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,0),(0,3657813529287152)]

def boxR02L : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,3657813529287152)]

def boxR02LL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,3657813529287152)]

def ruleR02LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02LL : EfficientHigh.check ruleR02LL boxR02LL = true := by decide +kernel

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LL boxR02LL).symm.trans geometryR02LL) hit

def boxR02LR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,3657813529287152)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 5 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(0,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,3657813529287152)]

def boxR02RL : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(0,2719696793371278),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,3657813529287152)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(16506554754733027,17685594380071100),(148558992792597245,155633230544625685),(0,7074237752028440),(8159090380113834,9518938776799473),(3767261088295419,4305441243766194),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,3657813529287152)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 5 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (366,9743,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR03L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR03LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(0,10878787173485113),(4305441243766194,5381801554707742),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit

def boxR03LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(0,10878787173485113),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR03LRL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(0,10878787173485113),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR03LRLL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(0,5439393586742556),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR03LRLLL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(0,5439393586742556),(5381801554707742,5919981710178516),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03LRLLL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LRLLL : EfficientHigh.check ruleR03LRLLL boxR03LRLLL = true := by decide +kernel

theorem areaR03LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLLL boxR03LRLLL).symm.trans geometryR03LRLLL) hit

def boxR03LRLLR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(0,5439393586742556),(5919981710178516,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR03LRLLRL : Box := [(0,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(0,5439393586742556),(5919981710178516,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR03LRLLRLL : Box := [(0,9432317002704587),(148558992792597245,150327552230604355),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(0,5439393586742556),(5919981710178516,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03LRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LRLLRLL : EfficientHigh.check ruleR03LRLLRLL boxR03LRLLRLL = true := by decide +kernel

theorem areaR03LRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLLRLL boxR03LRLLRLL).symm.trans geometryR03LRLLRLL) hit

def boxR03LRLLRLR : Box := [(9432317002704587,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(0,5439393586742556),(5919981710178516,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03LRLLRLR : FullHigh.Rule := .corner [⟨⟨53359808838572544,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨18697785199355392,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LRLLRLR : EfficientHigh.check ruleR03LRLLRLR boxR03LRLLRLR = true := by decide +kernel

theorem areaR03LRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLLRLR boxR03LRLLRLR).symm.trans geometryR03LRLLRLR) hit

theorem areaR03LRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRLLRL 0 hit with left | right
  · exact areaR03LRLLRLL p w left
  · exact areaR03LRLLRLR p w right

def boxR03LRLLRR : Box := [(0,18864634005409174),(150327552230604355,152096111668611465),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(0,5439393586742556),(5919981710178516,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03LRLLRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LRLLRR : EfficientHigh.check ruleR03LRLLRR boxR03LRLLRR = true := by decide +kernel

theorem areaR03LRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLLRR boxR03LRLLRR).symm.trans geometryR03LRLLRR) hit

theorem areaR03LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRLLR 1 hit with left | right
  · exact areaR03LRLLRL p w left
  · exact areaR03LRLLRR p w right

theorem areaR03LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRLL 6 hit with left | right
  · exact areaR03LRLLL p w left
  · exact areaR03LRLLR p w right

def boxR03LRLR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR03LRLR : EfficientHigh.check ruleR03LRLR boxR03LRLR = true := by decide +kernel

theorem areaR03LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLR boxR03LRLR).symm.trans geometryR03LRLR) hit

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRL 5 hit with left | right
  · exact areaR03LRLL p w left
  · exact areaR03LRLR p w right

def boxR03LRR : Box := [(0,18864634005409174),(152096111668611465,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(4305441243766194,5381801554707742),(0,10878787173485113),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 1 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(5381801554707742,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (366,9830,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR04L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,5381801554707742),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR04LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,5381801554707742),(0,10878787173485113),(4305441243766194,5381801554707742),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit

def boxR04LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,5381801554707742),(0,10878787173485113),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR04LRL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,5381801554707742),(0,10878787173485113),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR04LRLL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,5381801554707742),(0,5439393586742556),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR04LRLLL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,5381801554707742),(0,5439393586742556),(5381801554707742,5919981710178516),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04LRLLL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LRLLL : EfficientHigh.check ruleR04LRLLL boxR04LRLLL = true := by decide +kernel

theorem areaR04LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRLLL boxR04LRLLL).symm.trans geometryR04LRLLL) hit

def boxR04LRLLR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,5381801554707742),(0,5439393586742556),(5919981710178516,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR04LRLLRL : Box := [(0,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,5381801554707742),(0,5439393586742556),(5919981710178516,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR04LRLLRLL : Box := [(0,9432317002704587),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,5381801554707742),(0,5439393586742556),(5919981710178516,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04LRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LRLLRLL : EfficientHigh.check ruleR04LRLLRLL boxR04LRLLRLL = true := by decide +kernel

theorem areaR04LRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRLLRLL boxR04LRLLRLL).symm.trans geometryR04LRLLRLL) hit

def boxR04LRLLRLR : Box := [(9432317002704587,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,5381801554707742),(0,5439393586742556),(5919981710178516,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04LRLLRLR : FullHigh.Rule := .corner [⟨⟨53359808838572544,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨18697785199355392,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LRLLRLR : EfficientHigh.check ruleR04LRLLRLR boxR04LRLLRLR = true := by decide +kernel

theorem areaR04LRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRLLRLR boxR04LRLLRLR).symm.trans geometryR04LRLLRLR) hit

theorem areaR04LRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LRLLRL 0 hit with left | right
  · exact areaR04LRLLRLL p w left
  · exact areaR04LRLLRLR p w right

def boxR04LRLLRR : Box := [(0,18864634005409174),(150327552230604355,152096111668611465),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,5381801554707742),(0,5439393586742556),(5919981710178516,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04LRLLRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LRLLRR : EfficientHigh.check ruleR04LRLLRR boxR04LRLLRR = true := by decide +kernel

theorem areaR04LRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRLLRR boxR04LRLLRR).symm.trans geometryR04LRLLRR) hit

theorem areaR04LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LRLLR 1 hit with left | right
  · exact areaR04LRLLRL p w left
  · exact areaR04LRLLRR p w right

theorem areaR04LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LRLL 6 hit with left | right
  · exact areaR04LRLLL p w left
  · exact areaR04LRLLR p w right

def boxR04LRLR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def boxR04LRLRL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(5381801554707742,5919981710178516),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04LRLRL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LRLRL : EfficientHigh.check ruleR04LRLRL boxR04LRLRL = true := by decide +kernel

theorem areaR04LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRLRL boxR04LRLRL).symm.trans geometryR04LRLRL) hit

def boxR04LRLRR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,5381801554707742),(5439393586742556,10878787173485113),(5919981710178516,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04LRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04LRLRR : EfficientHigh.check ruleR04LRLRR boxR04LRLRR = true := by decide +kernel

theorem areaR04LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRLRR boxR04LRLRR).symm.trans geometryR04LRLRR) hit

theorem areaR04LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LRLR 6 hit with left | right
  · exact areaR04LRLRL p w left
  · exact areaR04LRLRR p w right

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LRL 5 hit with left | right
  · exact areaR04LRLL p w left
  · exact areaR04LRLR p w right

def boxR04LRR : Box := [(0,18864634005409174),(152096111668611465,155633230544625685),(0,14148475504056880),(10878787173485113,16318180760227669),(4305441243766194,5381801554707742),(0,10878787173485113),(5381801554707742,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 1 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,16318180760227669),(5381801554707742,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (366,9830,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(16318180760227669,21757574346970226),(4305441243766194,6458161865649291),(0,10878787173485113),(4305441243766194,6458161865649291),(-5439393586742557,0),(0,8610882487532388)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 4]⟩,.terminal⟩] (.branch (0,0) (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done)) .done)

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (366,9830,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(11790396253380733,14148475504056880),(152096111668611465,155633230544625685),(0,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,2719696793371278),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR06L : Box := [(11790396253380733,12969435878718806),(152096111668611465,155633230544625685),(0,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,2719696793371278),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨29428511158660608,[1, 4, 7, 0, 8, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨34203345130316032,[0, 8, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8425737748951296,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(12969435878718806,14148475504056880),(152096111668611465,155633230544625685),(0,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,2719696793371278),(8072702332061613,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def boxR06RL : Box := [(12969435878718806,14148475504056880),(152096111668611465,155633230544625685),(0,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,2719696793371278),(8072702332061613,8341792409797000),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨29428511158660608,[1, 4, 7, 0, 8, 3]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨34203345130316032,[0, 8, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩,⟨⟨8425737748951296,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(12969435878718806,14148475504056880),(152096111668611465,155633230544625685),(0,7074237752028440),(10878787173485113,12238635570170752),(4305441243766194,6458161865649291),(0,2719696793371278),(8341792409797000,8610882487532388),(-2719696793371279,0),(0,4305441243766194)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 10, 1, 4, 12]⟩,(.cut 3 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) (.branch (2,0) .done (.branch (1,0) .done (.branch (0,0) .done .done))) .done))

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (366,9922,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(14148475504056880,16506554754733027),(155633230544625685,159170349420639905),(0,7074237752028440),(13598483966856391,14958332363542030),(4305441243766194,5381801554707742),(5439393586742556,8159090380113834),(8341792409797000,8610882487532388),(-2719696793371279,0),(0,3542177664102906)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (366,10041,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8189823304258982)]

def boxR08L : Box := [(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8189823304258982)]

def boxR08LL : Box := [(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,6996342021120065),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8189823304258982)]

def boxR08LLL : Box := [(9432317002704587,14148475504056880),(141484755040568805,143253314478575915),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,6996342021120065),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8189823304258982)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨56584514541902848,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15473079496025088,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (1,3) .done .done) .done)

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit

def boxR08LLR : Box := [(9432317002704587,14148475504056880),(143253314478575915,145021873916583025),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,6996342021120065),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8189823304258982)]

def boxR08LLRL : Box := [(9432317002704587,14148475504056880),(143253314478575915,145021873916583025),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,6996342021120065),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,4094911652129491)]

def ruleR08LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 3, 4, 7, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LLRL : EfficientHigh.check ruleR08LLRL boxR08LLRL = true := by decide +kernel

theorem areaR08LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRL boxR08LLRL).symm.trans geometryR08LLRL) hit

def boxR08LLRR : Box := [(9432317002704587,14148475504056880),(143253314478575915,145021873916583025),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,6996342021120065),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(4094911652129491,8189823304258982)]

def ruleR08LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 4, 12]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR08LLRR : EfficientHigh.check ruleR08LLRR boxR08LLRR = true := by decide +kernel

theorem areaR08LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRR boxR08LLRR).symm.trans geometryR08LLRR) hit

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLR 8 hit with left | right
  · exact areaR08LLRL p w left
  · exact areaR08LLRR p w right

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(0,14148475504056880),(16318180760227669,21757574346970226),(6996342021120065,7534522176590839),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8189823304258982)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨56584514541902848,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15473079496025088,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(9432317002704587,14148475504056880),(141484755040568805,145021873916583025),(0,14148475504056880),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8189823304258982)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨56584514541902848,[8, 1, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨15473079496025088,[8, 3, 6, 4, 7, 0]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (366,10107,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR09L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,7534522176590839),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR09LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,7534522176590839),(0,10878787173485113),(6458161865649291,7534522176590839),(-5439393586742557,0),(0,8610882487532388)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit

def boxR09LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,7534522176590839),(0,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR09LRL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,7534522176590839),(0,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR09LRLL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,7534522176590839),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR09LRLLL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,7534522176590839),(0,5439393586742556),(7534522176590839,8072702332061613),(-5439393586742557,0),(0,8610882487532388)]

def ruleR09LRLLL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LRLLL : EfficientHigh.check ruleR09LRLLL boxR09LRLLL = true := by decide +kernel

theorem areaR09LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLLL boxR09LRLLL).symm.trans geometryR09LRLLL) hit

def boxR09LRLLR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,7534522176590839),(0,5439393586742556),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR09LRLLRL : Box := [(0,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,7534522176590839),(0,5439393586742556),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR09LRLLRLL : Box := [(0,9432317002704587),(148558992792597245,150327552230604355),(0,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,7534522176590839),(0,5439393586742556),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR09LRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LRLLRLL : EfficientHigh.check ruleR09LRLLRLL boxR09LRLLRLL = true := by decide +kernel

theorem areaR09LRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLLRLL boxR09LRLLRLL).symm.trans geometryR09LRLLRLL) hit

def boxR09LRLLRLR : Box := [(9432317002704587,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,7534522176590839),(0,5439393586742556),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR09LRLLRLR : FullHigh.Rule := .corner [⟨⟨53359808838572544,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨18697785199355392,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LRLLRLR : EfficientHigh.check ruleR09LRLLRLR boxR09LRLLRLR = true := by decide +kernel

theorem areaR09LRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLLRLR boxR09LRLLRLR).symm.trans geometryR09LRLLRLR) hit

theorem areaR09LRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRLLRL 0 hit with left | right
  · exact areaR09LRLLRLL p w left
  · exact areaR09LRLLRLR p w right

def boxR09LRLLRR : Box := [(0,18864634005409174),(150327552230604355,152096111668611465),(0,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,7534522176590839),(0,5439393586742556),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR09LRLLRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LRLLRR : EfficientHigh.check ruleR09LRLLRR boxR09LRLLRR = true := by decide +kernel

theorem areaR09LRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLLRR boxR09LRLLRR).symm.trans geometryR09LRLLRR) hit

theorem areaR09LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRLLR 1 hit with left | right
  · exact areaR09LRLLRL p w left
  · exact areaR09LRLLRR p w right

theorem areaR09LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRLL 6 hit with left | right
  · exact areaR09LRLLL p w left
  · exact areaR09LRLLR p w right

def boxR09LRLR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR09LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09LRLR : EfficientHigh.check ruleR09LRLR boxR09LRLR = true := by decide +kernel

theorem areaR09LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRLR boxR09LRLR).symm.trans geometryR09LRLR) hit

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LRL 5 hit with left | right
  · exact areaR09LRLL p w left
  · exact areaR09LRLR p w right

def boxR09LRR : Box := [(0,18864634005409174),(152096111668611465,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(6458161865649291,7534522176590839),(0,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 1 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (366,10132,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR10L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR10LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,10878787173485113),(6458161865649291,7534522176590839),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit

def boxR10LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR10LRL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR10LRLL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR10LRLLL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,5439393586742556),(7534522176590839,8072702332061613),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10LRLLL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LRLLL : EfficientHigh.check ruleR10LRLLL boxR10LRLLL = true := by decide +kernel

theorem areaR10LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLL boxR10LRLLL).symm.trans geometryR10LRLLL) hit

def boxR10LRLLR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,5439393586742556),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR10LRLLRL : Box := [(0,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,5439393586742556),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR10LRLLRLL : Box := [(0,9432317002704587),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,5439393586742556),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10LRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LRLLRLL : EfficientHigh.check ruleR10LRLLRLL boxR10LRLLRLL = true := by decide +kernel

theorem areaR10LRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLRLL boxR10LRLLRLL).symm.trans geometryR10LRLLRLL) hit

def boxR10LRLLRLR : Box := [(9432317002704587,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,5439393586742556),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10LRLLRLR : FullHigh.Rule := .corner [⟨⟨53359808838572544,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨18697785199355392,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LRLLRLR : EfficientHigh.check ruleR10LRLLRLR boxR10LRLLRLR = true := by decide +kernel

theorem areaR10LRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLRLR boxR10LRLLRLR).symm.trans geometryR10LRLLRLR) hit

theorem areaR10LRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLLRL 0 hit with left | right
  · exact areaR10LRLLRLL p w left
  · exact areaR10LRLLRLR p w right

def boxR10LRLLRR : Box := [(0,18864634005409174),(150327552230604355,152096111668611465),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,5439393586742556),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10LRLLRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LRLLRR : EfficientHigh.check ruleR10LRLLRR boxR10LRLLRR = true := by decide +kernel

theorem areaR10LRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLLRR boxR10LRLLRR).symm.trans geometryR10LRLLRR) hit

theorem areaR10LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLLR 1 hit with left | right
  · exact areaR10LRLLRL p w left
  · exact areaR10LRLLRR p w right

theorem areaR10LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLL 6 hit with left | right
  · exact areaR10LRLLL p w left
  · exact areaR10LRLLR p w right

def boxR10LRLR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR10LRLRL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(7534522176590839,8072702332061613),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10LRLRL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LRLRL : EfficientHigh.check ruleR10LRLRL boxR10LRLRL = true := by decide +kernel

theorem areaR10LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLRL boxR10LRLRL).symm.trans geometryR10LRLRL) hit

def boxR10LRLRR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR10LRLRRL : Box := [(0,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR10LRLRRLL : Box := [(0,9432317002704587),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10LRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LRLRRLL : EfficientHigh.check ruleR10LRLRRLL boxR10LRLRRLL = true := by decide +kernel

theorem areaR10LRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLRRLL boxR10LRLRRLL).symm.trans geometryR10LRLRRLL) hit

def boxR10LRLRRLR : Box := [(9432317002704587,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10LRLRRLR : FullHigh.Rule := .corner [⟨⟨53359808838572544,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨18697785199355392,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LRLRRLR : EfficientHigh.check ruleR10LRLRRLR boxR10LRLRRLR = true := by decide +kernel

theorem areaR10LRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLRRLR boxR10LRLRRLR).symm.trans geometryR10LRLRRLR) hit

theorem areaR10LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLRRL 0 hit with left | right
  · exact areaR10LRLRRLL p w left
  · exact areaR10LRLRRLR p w right

def boxR10LRLRRR : Box := [(0,18864634005409174),(150327552230604355,152096111668611465),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10LRLRRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LRLRRR : EfficientHigh.check ruleR10LRLRRR boxR10LRLRRR = true := by decide +kernel

theorem areaR10LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRLRRR boxR10LRLRRR).symm.trans geometryR10LRLRRR) hit

theorem areaR10LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLRR 1 hit with left | right
  · exact areaR10LRLRRL p w left
  · exact areaR10LRLRRR p w right

theorem areaR10LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRLR 6 hit with left | right
  · exact areaR10LRLRL p w left
  · exact areaR10LRLRR p w right

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRL 5 hit with left | right
  · exact areaR10LRLL p w left
  · exact areaR10LRLR p w right

def boxR10LRR : Box := [(0,18864634005409174),(152096111668611465,155633230544625685),(0,14148475504056880),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 1 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (366,10132,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR11L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR11LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,10878787173485113),(6458161865649291,7534522176590839),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit

def boxR11LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR11LRL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR11LRLL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR11LRLLL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,5439393586742556),(7534522176590839,8072702332061613),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11LRLLL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LRLLL : EfficientHigh.check ruleR11LRLLL boxR11LRLLL = true := by decide +kernel

theorem areaR11LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLLL boxR11LRLLL).symm.trans geometryR11LRLLL) hit

def boxR11LRLLR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,5439393586742556),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR11LRLLRL : Box := [(0,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,5439393586742556),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR11LRLLRLL : Box := [(0,9432317002704587),(148558992792597245,150327552230604355),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,5439393586742556),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11LRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11LRLLRLL : EfficientHigh.check ruleR11LRLLRLL boxR11LRLLRLL = true := by decide +kernel

theorem areaR11LRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLLRLL boxR11LRLLRLL).symm.trans geometryR11LRLLRLL) hit

def boxR11LRLLRLR : Box := [(9432317002704587,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,5439393586742556),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11LRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 3, 4]⟩,.terminal⟩] (.branch (0,0) (.branch (0,3) .done .done) .done)

theorem geometryR11LRLLRLR : EfficientHigh.check ruleR11LRLLRLR boxR11LRLLRLR = true := by decide +kernel

theorem areaR11LRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLLRLR boxR11LRLLRLR).symm.trans geometryR11LRLLRLR) hit

theorem areaR11LRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRLLRL 0 hit with left | right
  · exact areaR11LRLLRLL p w left
  · exact areaR11LRLLRLR p w right

def boxR11LRLLRR : Box := [(0,18864634005409174),(150327552230604355,152096111668611465),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,5439393586742556),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11LRLLRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LRLLRR : EfficientHigh.check ruleR11LRLLRR boxR11LRLLRR = true := by decide +kernel

theorem areaR11LRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLLRR boxR11LRLLRR).symm.trans geometryR11LRLLRR) hit

theorem areaR11LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRLLR 1 hit with left | right
  · exact areaR11LRLLRL p w left
  · exact areaR11LRLLRR p w right

theorem areaR11LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRLL 6 hit with left | right
  · exact areaR11LRLLL p w left
  · exact areaR11LRLLR p w right

def boxR11LRLR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR11LRLRL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(7534522176590839,8072702332061613),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11LRLRL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LRLRL : EfficientHigh.check ruleR11LRLRL boxR11LRLRL = true := by decide +kernel

theorem areaR11LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLRL boxR11LRLRL).symm.trans geometryR11LRLRL) hit

def boxR11LRLRR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR11LRLRRL : Box := [(0,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR11LRLRRLL : Box := [(0,9432317002704587),(148558992792597245,150327552230604355),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11LRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 4]⟩,.terminal⟩] .done

theorem geometryR11LRLRRLL : EfficientHigh.check ruleR11LRLRRLL boxR11LRLRRLL = true := by decide +kernel

theorem areaR11LRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLRRLL boxR11LRLRRLL).symm.trans geometryR11LRLRRLL) hit

def boxR11LRLRRLR : Box := [(9432317002704587,18864634005409174),(148558992792597245,150327552230604355),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11LRLRRLR : FullHigh.Rule := .corner [⟨⟨53359808838572544,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨18697785199355392,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LRLRRLR : EfficientHigh.check ruleR11LRLRRLR boxR11LRLRRLR = true := by decide +kernel

theorem areaR11LRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLRRLR boxR11LRLRRLR).symm.trans geometryR11LRLRRLR) hit

theorem areaR11LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRLRRL 0 hit with left | right
  · exact areaR11LRLRRLL p w left
  · exact areaR11LRLRRLR p w right

def boxR11LRLRRR : Box := [(0,18864634005409174),(150327552230604355,152096111668611465),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11LRLRRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LRLRRR : EfficientHigh.check ruleR11LRLRRR boxR11LRLRRR = true := by decide +kernel

theorem areaR11LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRLRRR boxR11LRLRRR).symm.trans geometryR11LRLRRR) hit

theorem areaR11LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRLRR 1 hit with left | right
  · exact areaR11LRLRRL p w left
  · exact areaR11LRLRRR p w right

theorem areaR11LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRLR 6 hit with left | right
  · exact areaR11LRLRL p w left
  · exact areaR11LRLRR p w right

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRL 5 hit with left | right
  · exact areaR11LRLL p w left
  · exact areaR11LRLR p w right

def boxR11LRR : Box := [(0,18864634005409174),(152096111668611465,155633230544625685),(0,14148475504056880),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 1 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(0,14148475504056880),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (366,10132,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR12L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR12LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,10878787173485113),(6458161865649291,7534522176590839),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit

def boxR12LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,10878787173485113),(7534522176590839,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR12LRL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,10878787173485113),(7534522176590839,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR12LRLL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,5439393586742556),(7534522176590839,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR12LRLLL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,5439393586742556),(7534522176590839,8072702332061613),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR12LRLLL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LRLLL : EfficientHigh.check ruleR12LRLLL boxR12LRLLL = true := by decide +kernel

theorem areaR12LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLLL boxR12LRLLL).symm.trans geometryR12LRLLL) hit

def boxR12LRLLR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,5439393586742556),(8072702332061613,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR12LRLLRL : Box := [(0,18864634005409174),(148558992792597245,150327552230604355),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,5439393586742556),(8072702332061613,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR12LRLLRLL : Box := [(0,9432317002704587),(148558992792597245,150327552230604355),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,5439393586742556),(8072702332061613,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR12LRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12LRLLRLL : EfficientHigh.check ruleR12LRLLRLL boxR12LRLLRLL = true := by decide +kernel

theorem areaR12LRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLLRLL boxR12LRLLRLL).symm.trans geometryR12LRLLRLL) hit

def boxR12LRLLRLR : Box := [(9432317002704587,18864634005409174),(148558992792597245,150327552230604355),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,5439393586742556),(8072702332061613,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR12LRLLRLR : FullHigh.Rule := .corner [⟨⟨53359808838572544,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨18697785199355392,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LRLLRLR : EfficientHigh.check ruleR12LRLLRLR boxR12LRLLRLR = true := by decide +kernel

theorem areaR12LRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLLRLR boxR12LRLLRLR).symm.trans geometryR12LRLLRLR) hit

theorem areaR12LRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLLRL 0 hit with left | right
  · exact areaR12LRLLRLL p w left
  · exact areaR12LRLLRLR p w right

def boxR12LRLLRR : Box := [(0,18864634005409174),(150327552230604355,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,5439393586742556),(8072702332061613,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR12LRLLRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LRLLRR : EfficientHigh.check ruleR12LRLLRR boxR12LRLLRR = true := by decide +kernel

theorem areaR12LRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLLRR boxR12LRLLRR).symm.trans geometryR12LRLLRR) hit

theorem areaR12LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLLR 1 hit with left | right
  · exact areaR12LRLLRL p w left
  · exact areaR12LRLLRR p w right

theorem areaR12LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLL 6 hit with left | right
  · exact areaR12LRLLL p w left
  · exact areaR12LRLLR p w right

def boxR12LRLR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR12LRLRL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(7534522176590839,8072702332061613),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR12LRLRL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LRLRL : EfficientHigh.check ruleR12LRLRL boxR12LRLRL = true := by decide +kernel

theorem areaR12LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRL boxR12LRLRL).symm.trans geometryR12LRLRL) hit

def boxR12LRLRR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR12LRLRRL : Box := [(0,18864634005409174),(148558992792597245,150327552230604355),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR12LRLRRLL : Box := [(0,9432317002704587),(148558992792597245,150327552230604355),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR12LRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 1, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12LRLRRLL : EfficientHigh.check ruleR12LRLRRLL boxR12LRLRRLL = true := by decide +kernel

theorem areaR12LRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRRLL boxR12LRLRRLL).symm.trans geometryR12LRLRRLL) hit

def boxR12LRLRRLR : Box := [(9432317002704587,18864634005409174),(148558992792597245,150327552230604355),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR12LRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR12LRLRRLR : EfficientHigh.check ruleR12LRLRRLR boxR12LRLRRLR = true := by decide +kernel

theorem areaR12LRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRRLR boxR12LRLRRLR).symm.trans geometryR12LRLRRLR) hit

theorem areaR12LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLRRL 0 hit with left | right
  · exact areaR12LRLRRLL p w left
  · exact areaR12LRLRRLR p w right

def boxR12LRLRRR : Box := [(0,18864634005409174),(150327552230604355,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR12LRLRRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LRLRRR : EfficientHigh.check ruleR12LRLRRR boxR12LRLRRR = true := by decide +kernel

theorem areaR12LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRLRRR boxR12LRLRRR).symm.trans geometryR12LRLRRR) hit

theorem areaR12LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLRR 1 hit with left | right
  · exact areaR12LRLRRL p w left
  · exact areaR12LRLRRR p w right

theorem areaR12LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRLR 6 hit with left | right
  · exact areaR12LRLRL p w left
  · exact areaR12LRLRR p w right

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LRL 5 hit with left | right
  · exact areaR12LRLL p w left
  · exact areaR12LRLR p w right

def boxR12LRR : Box := [(0,18864634005409174),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,10878787173485113),(7534522176590839,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 1 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (366,10132,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR13L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR13LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,10878787173485113),(6458161865649291,7534522176590839),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit

def boxR13LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,10878787173485113),(7534522176590839,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR13LRL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,10878787173485113),(7534522176590839,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def boxR13LRLL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,5439393586742556),(7534522176590839,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR13LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 4, 7, 12]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR13LRLL : EfficientHigh.check ruleR13LRLL boxR13LRLL = true := by decide +kernel

theorem areaR13LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLL boxR13LRLL).symm.trans geometryR13LRLL) hit

def boxR13LRLR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR13LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 3, 4, 12]⟩,.terminal⟩] (.branch (0,0) (.branch (2,0) .done .done) .done)

theorem geometryR13LRLR : EfficientHigh.check ruleR13LRLR boxR13LRLR = true := by decide +kernel

theorem areaR13LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLR boxR13LRLR).symm.trans geometryR13LRLR) hit

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRL 5 hit with left | right
  · exact areaR13LRLL p w left
  · exact areaR13LRLR p w right

def boxR13LRR : Box := [(0,18864634005409174),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,10878787173485113),(7534522176590839,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 1 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 6 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-10878787173485114,-5439393586742557),(0,8610882487532388)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (366,10132,5,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR14L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR14LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,10878787173485113),(6458161865649291,7534522176590839),(-5439393586742557,0),(0,8610882487532388)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit

def boxR14LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR14LRL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR14LRLL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR14LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 4, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,0) .done (.branch (2,0) (.branch (2,1) .done .done) .done)) .done)

theorem geometryR14LRLL : EfficientHigh.check ruleR14LRLL boxR14LRLL = true := by decide +kernel

theorem areaR14LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLL boxR14LRLL).symm.trans geometryR14LRLL) hit

def boxR14LRLR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR14LRLRL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(7534522176590839,8072702332061613),(-5439393586742557,0),(0,8610882487532388)]

def ruleR14LRLRL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LRLRL : EfficientHigh.check ruleR14LRLRL boxR14LRLRL = true := by decide +kernel

theorem areaR14LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRL boxR14LRLRL).symm.trans geometryR14LRLRL) hit

def boxR14LRLRR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR14LRLRRL : Box := [(0,18864634005409174),(148558992792597245,150327552230604355),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR14LRLRRLL : Box := [(0,9432317002704587),(148558992792597245,150327552230604355),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR14LRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LRLRRLL : EfficientHigh.check ruleR14LRLRRLL boxR14LRLRRLL = true := by decide +kernel

theorem areaR14LRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRRLL boxR14LRLRRLL).symm.trans geometryR14LRLRRLL) hit

def boxR14LRLRRLR : Box := [(9432317002704587,18864634005409174),(148558992792597245,150327552230604355),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR14LRLRRLR : FullHigh.Rule := .corner [⟨⟨53359808838572544,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨18697785199355392,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LRLRRLR : EfficientHigh.check ruleR14LRLRRLR boxR14LRLRRLR = true := by decide +kernel

theorem areaR14LRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRRLR boxR14LRLRRLR).symm.trans geometryR14LRLRRLR) hit

theorem areaR14LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLRRL 0 hit with left | right
  · exact areaR14LRLRRLL p w left
  · exact areaR14LRLRRLR p w right

def boxR14LRLRRR : Box := [(0,18864634005409174),(150327552230604355,152096111668611465),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR14LRLRRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LRLRRR : EfficientHigh.check ruleR14LRLRRR boxR14LRLRRR = true := by decide +kernel

theorem areaR14LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRRR boxR14LRLRRR).symm.trans geometryR14LRLRRR) hit

theorem areaR14LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLRR 1 hit with left | right
  · exact areaR14LRLRRL p w left
  · exact areaR14LRLRRR p w right

theorem areaR14LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLR 6 hit with left | right
  · exact areaR14LRLRL p w left
  · exact areaR14LRLRR p w right

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRL 5 hit with left | right
  · exact areaR14LRLL p w left
  · exact areaR14LRLR p w right

def boxR14LRR : Box := [(0,18864634005409174),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(6458161865649291,7534522176590839),(0,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 1 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 6 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(10878787173485113,16318180760227669),(7534522176590839,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 4 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (366,10132,6,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR15L : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR15LL : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,10878787173485113),(6458161865649291,7534522176590839),(-5439393586742557,0),(0,8610882487532388)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit

def boxR15LR : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR15LRL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR15LRLL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,5439393586742556),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR15LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 3, 11, 4, 7]⟩,(.cut 2 5 true (.side 3 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,3) .done .done) .done)

theorem geometryR15LRLL : EfficientHigh.check ruleR15LRLL boxR15LRLL = true := by decide +kernel

theorem areaR15LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLL boxR15LRLL).symm.trans geometryR15LRLL) hit

def boxR15LRLR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR15LRLRL : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(7534522176590839,8072702332061613),(-5439393586742557,0),(0,8610882487532388)]

def ruleR15LRLRL : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15LRLRL : EfficientHigh.check ruleR15LRLRL boxR15LRLRL = true := by decide +kernel

theorem areaR15LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLRL boxR15LRLRL).symm.trans geometryR15LRLRL) hit

def boxR15LRLRR : Box := [(0,18864634005409174),(148558992792597245,152096111668611465),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR15LRLRRL : Box := [(0,18864634005409174),(148558992792597245,150327552230604355),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def boxR15LRLRRLL : Box := [(0,9432317002704587),(148558992792597245,150327552230604355),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR15LRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15LRLRRLL : EfficientHigh.check ruleR15LRLRRLL boxR15LRLRRLL = true := by decide +kernel

theorem areaR15LRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLRRLL boxR15LRLRRLL).symm.trans geometryR15LRLRRLL) hit

def boxR15LRLRRLR : Box := [(9432317002704587,18864634005409174),(148558992792597245,150327552230604355),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR15LRLRRLR : FullHigh.Rule := .corner [⟨⟨53359808838572544,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨18697785199355392,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15LRLRRLR : EfficientHigh.check ruleR15LRLRRLR boxR15LRLRRLR = true := by decide +kernel

theorem areaR15LRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLRRLR boxR15LRLRRLR).symm.trans geometryR15LRLRRLR) hit

theorem areaR15LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLRRL 0 hit with left | right
  · exact areaR15LRLRRLL p w left
  · exact areaR15LRLRRLR p w right

def boxR15LRLRRR : Box := [(0,18864634005409174),(150327552230604355,152096111668611465),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(5439393586742556,10878787173485113),(8072702332061613,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR15LRLRRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15LRLRRR : EfficientHigh.check ruleR15LRLRRR boxR15LRLRRR = true := by decide +kernel

theorem areaR15LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLRRR boxR15LRLRRR).symm.trans geometryR15LRLRRR) hit

theorem areaR15LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLRR 1 hit with left | right
  · exact areaR15LRLRRL p w left
  · exact areaR15LRLRRR p w right

theorem areaR15LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLR 6 hit with left | right
  · exact areaR15LRLRL p w left
  · exact areaR15LRLRR p w right

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRL 5 hit with left | right
  · exact areaR15LRLL p w left
  · exact areaR15LRLR p w right

def boxR15LRR : Box := [(0,18864634005409174),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(6458161865649291,7534522176590839),(0,10878787173485113),(7534522176590839,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 1 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 6 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,18864634005409174),(148558992792597245,155633230544625685),(14148475504056880,28296951008113761),(16318180760227669,21757574346970226),(7534522176590839,8610882487532388),(0,10878787173485113),(6458161865649291,8610882487532388),(-5439393586742557,0),(0,8610882487532388)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨60202342547014400,[0, 8, 1, 4]⟩,.terminal⟩,⟨⟨11855251490913536,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 4 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (366,10132,7,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0366B004
