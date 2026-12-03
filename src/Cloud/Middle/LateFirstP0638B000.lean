import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0638B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(0,5439393586742556),(2495491390962116,8610882487532388),(0,5439393586742556),(8610882487532388,14547638485026995),(0,2719696793371278),(0,4305441243766194)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 5, 4, 6]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (638,1041,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(5439393586742556,10878787173485113),(762535797963505,8610882487532388),(5439393586742556,10878787173485113),(8610882487532388,14976009352367431),(0,2719696793371278),(0,4305441243766194)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 1, 11, 5, 4, 6]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (638,1041,6,0) = some boxR01 := by native_decide

def boxR02 : Box := [(14148475504056880,18864634005409174),(240524083568966969,254672559073023850),(7074237752028440,10611356628042660),(0,5439393586742556),(952067446409586,8610882487532388),(0,5439393586742556),(8610882487532388,15499508493628917),(0,2719696793371278),(0,4305441243766194)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 5, 4, 6]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (638,1041,7,0) = some boxR02 := by native_decide

def boxR03 : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(0,5439393586742556),(8610882487532388,16605318743253767),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR03L : Box := [(14148475504056880,16506554754733027),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(0,5439393586742556),(8610882487532388,16605318743253767),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR03LL : Box := [(14148475504056880,16506554754733027),(226375608064910089,240524083568966969),(7074237752028440,8842797190035550),(0,5439393586742556),(8610882487532388,16605318743253767),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨36028797018963968,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36028797018963968,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit

def boxR03LR : Box := [(14148475504056880,16506554754733027),(226375608064910089,240524083568966969),(8842797190035550,10611356628042660),(0,5439393586742556),(8610882487532388,16605318743253767),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR03LRL : Box := [(14148475504056880,16506554754733027),(226375608064910089,240524083568966969),(8842797190035550,10611356628042660),(0,2719696793371278),(8610882487532388,16605318743253767),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def boxR03LRLL : Box := [(14148475504056880,16506554754733027),(226375608064910089,240524083568966969),(8842797190035550,10611356628042660),(0,2719696793371278),(8610882487532388,16605318743253767),(0,5439393586742556),(8610882487532388,12916323731298582),(0,2719696793371278),(0,4305441243766194)]

def ruleR03LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 5, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LRLL : EfficientHigh.check ruleR03LRLL boxR03LRLL = true := by decide +kernel

theorem areaR03LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLL boxR03LRLL).symm.trans geometryR03LRLL) hit

def boxR03LRLR : Box := [(14148475504056880,16506554754733027),(226375608064910089,240524083568966969),(8842797190035550,10611356628042660),(0,2719696793371278),(8610882487532388,16605318743253767),(0,5439393586742556),(12916323731298582,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR03LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 5, 4, 6]⟩,.terminal⟩] .done

theorem geometryR03LRLR : EfficientHigh.check ruleR03LRLR boxR03LRLR = true := by decide +kernel

theorem areaR03LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRLR boxR03LRLR).symm.trans geometryR03LRLR) hit

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LRL 6 hit with left | right
  · exact areaR03LRLL p w left
  · exact areaR03LRLR p w right

def boxR03LRR : Box := [(14148475504056880,16506554754733027),(226375608064910089,240524083568966969),(8842797190035550,10611356628042660),(2719696793371278,5439393586742556),(8610882487532388,16605318743253767),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 11, 5, 4, 6]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 3 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(16506554754733027,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,10611356628042660),(0,5439393586742556),(8610882487532388,16605318743253767),(0,5439393586742556),(8610882487532388,17221764975064777),(0,2719696793371278),(0,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨36028797018963968,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨36028797018963968,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (638,1041,10,0) = some boxR03 := by native_decide

def boxR04 : Box := [(14148475504056880,18864634005409174),(226375608064910089,240524083568966969),(7074237752028440,14148475504056880),(10878787173485113,16318180760227669),(8610882487532388,13851314248497121),(10878787173485113,16318180760227669),(8610882487532388,17221764975064777),(0,2719696793371278),(2152720621883097,4305441243766194)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨31405864384063744,[2, 1, 11, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨13019947459870464,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨24467906973454336,[4, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨2528303194437376,[0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨635572026102016,[0, 2, 1, 3, 4]⟩,.terminal⟩] (.branch (0,3) (.branch (2,1) (.branch (2,0) (.branch (2,3) .done .done) .done) .done) .done)

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (638,1186,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,4716158501352293),(240524083568966969,254672559073023850),(17685594380071100,21222713256085320),(16318180760227669,21757574346970226),(0,4305441243766194),(10878787173485113,16318180760227669),(1274340712288576,8610882487532388),(0,5439393586742556),(6458161865649291,8610882487532388)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (638,1691,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(16506554754733027,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR06L : Box := [(16506554754733027,17685594380071100),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR06LL : Box := [(16506554754733027,17685594380071100),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,5381801554707742),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done) .done)

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit

def boxR06LR : Box := [(16506554754733027,17685594380071100),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(5381801554707742,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR06LRL : Box := [(16506554754733027,17685594380071100),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(5381801554707742,5919981710178516),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done (.branch (1,1) .done (.branch (2,0) (.branch (2,1) .done .done) .done)))) .done) .done)

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit

def boxR06LRR : Box := [(16506554754733027,17685594380071100),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def boxR06LRRL : Box := [(16506554754733027,17685594380071100),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,6458161865649291),(0,2719696793371278),(0,4305441243766194)]

def ruleR06LRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 7, 8, 1, 11, 5, 4]⟩,(.cut 2 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06LRRL : EfficientHigh.check ruleR06LRRL boxR06LRRL = true := by decide +kernel

theorem areaR06LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRL boxR06LRRL).symm.trans geometryR06LRRL) hit

def boxR06LRRR : Box := [(16506554754733027,17685594380071100),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(5919981710178516,6458161865649291),(2719696793371278,5439393586742556),(6458161865649291,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR06LRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR06LRRR : EfficientHigh.check ruleR06LRRR boxR06LRRR = true := by decide +kernel

theorem areaR06LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRRR boxR06LRRR).symm.trans geometryR06LRRR) hit

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LRR 6 hit with left | right
  · exact areaR06LRRL p w left
  · exact areaR06LRRR p w right

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 4 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 4 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(17685594380071100,18864634005409174),(254672559073023850,261746796825052290),(7074237752028440,14148475504056880),(8159090380113834,10878787173485113),(4305441243766194,6458161865649291),(2719696793371278,5439393586742556),(4305441243766194,8610882487532388),(0,2719696793371278),(0,4305441243766194)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (638,1838,7,0) = some boxR06 := by native_decide

def boxR07 : Box := [(12969435878718806,14148475504056880),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(13598483966856391,13768465016442095),(5247256515840048,5381801554707742),(4759469388399736,5439393586742556),(6633944925152935,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 3, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 1 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (638,1895,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(12969435878718806,14148475504056880),(258209677949038070,259978237387045180),(3537118876014220,7074237752028440),(13598483966856391,13768465016442095),(5247256515840048,5381801554707742),(4759469388399736,5439393586742556),(6519116105021914,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR08L : Box := [(12969435878718806,13558955691387843),(258209677949038070,259978237387045180),(3537118876014220,7074237752028440),(13598483966856391,13768465016442095),(5247256515840048,5381801554707742),(4759469388399736,5439393586742556),(6519116105021914,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]

def boxR08LL : Box := [(12969435878718806,13264195785053324),(258209677949038070,259978237387045180),(3537118876014220,7074237752028440),(13598483966856391,13768465016442095),(5247256515840048,5381801554707742),(4759469388399736,5439393586742556),(6519116105021914,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 10, 3, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit

def boxR08LR : Box := [(13264195785053324,13558955691387843),(258209677949038070,259978237387045180),(3537118876014220,7074237752028440),(13598483966856391,13768465016442095),(5247256515840048,5381801554707742),(4759469388399736,5439393586742556),(6519116105021914,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 0 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(13558955691387843,14148475504056880),(258209677949038070,259978237387045180),(3537118876014220,7074237752028440),(13598483966856391,13768465016442095),(5247256515840048,5381801554707742),(4759469388399736,5439393586742556),(6519116105021914,7534522176590839),(0,1359848396685639),(1076360310941548,2152720621883097)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 1, 5, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 0 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (638,1895,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(4716158501352293,9432317002704587),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(10198862975142293,10878787173485113),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(1883630544147709,2152720621883097)]

def boxR09L : Box := [(4716158501352293,9432317002704587),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(10198862975142293,10878787173485113),(10763603109415485,11032693187150872),(1359848396685639,2719696793371278),(1883630544147709,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 3, 1, 11, 5, 4, 6, 12]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(4716158501352293,9432317002704587),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(10198862975142293,10878787173485113),(11032693187150872,11301783264886259),(1359848396685639,2719696793371278),(1883630544147709,2152720621883097)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨19742048777258240,[5, 6, 0, 7, 10, 1]⟩,.terminal⟩,⟨⟨52315545260669696,[5, 6, 0, 9, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (638,2562,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(4716158501352293,9432317002704587),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(10198862975142293,10878787173485113),(10763603109415485,11301783264886259),(0,1359848396685639),(1883630544147709,2152720621883097)]

def boxR10L : Box := [(4716158501352293,9432317002704587),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(10198862975142293,10878787173485113),(10763603109415485,11032693187150872),(0,1359848396685639),(1883630544147709,2152720621883097)]

def boxR10LL : Box := [(4716158501352293,9432317002704587),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(10198862975142293,10878787173485113),(10763603109415485,11032693187150872),(0,1359848396685639),(1883630544147709,2018175583015403)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨19742048777258240,[5, 6, 0, 7, 10, 1]⟩,.terminal⟩,⟨⟨52315545260669696,[5, 6, 0, 9, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit

def boxR10LR : Box := [(4716158501352293,9432317002704587),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(10198862975142293,10878787173485113),(10763603109415485,11032693187150872),(0,1359848396685639),(2018175583015403,2152720621883097)]

def boxR10LRL : Box := [(4716158501352293,9432317002704587),(258209677949038070,259978237387045180),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(10198862975142293,10878787173485113),(10763603109415485,11032693187150872),(0,1359848396685639),(2018175583015403,2152720621883097)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨19742048777258240,[5, 6, 0, 7, 10, 1]⟩,.terminal⟩,⟨⟨52315545260669696,[5, 6, 0, 9, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit

def boxR10LRR : Box := [(4716158501352293,9432317002704587),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(10198862975142293,10878787173485113),(10763603109415485,11032693187150872),(0,1359848396685639),(2018175583015403,2152720621883097)]

def boxR10LRRL : Box := [(4716158501352293,9432317002704587),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,7534522176590839),(10198862975142293,10878787173485113),(10763603109415485,11032693187150872),(0,1359848396685639),(2018175583015403,2152720621883097)]

def ruleR10LRRL : FullHigh.Rule := .corner [⟨⟨48707504054051584,[5, 6, 0, 9, 7, 10, 1]⟩,.terminal⟩,⟨⟨23350089983876352,[3, 1, 5, 4, 12, 0, 2]⟩,.terminal⟩] .done

theorem geometryR10LRRL : EfficientHigh.check ruleR10LRRL boxR10LRRL = true := by decide +kernel

theorem areaR10LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRL boxR10LRRL).symm.trans geometryR10LRRL) hit

def boxR10LRRR : Box := [(4716158501352293,9432317002704587),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(10198862975142293,10878787173485113),(10763603109415485,11032693187150872),(0,1359848396685639),(2018175583015403,2152720621883097)]

def boxR10LRRRL : Box := [(4716158501352293,9432317002704587),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(10198862975142293,10538825074313703),(10763603109415485,11032693187150872),(0,1359848396685639),(2018175583015403,2152720621883097)]

def ruleR10LRRRL : FullHigh.Rule := .corner [⟨⟨19742048777258240,[5, 6, 0, 7, 10, 1]⟩,.terminal⟩,⟨⟨52315545260669696,[5, 6, 0, 9, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR10LRRRL : EfficientHigh.check ruleR10LRRRL boxR10LRRRL = true := by decide +kernel

theorem areaR10LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRRL boxR10LRRRL).symm.trans geometryR10LRRRL) hit

def boxR10LRRRR : Box := [(4716158501352293,9432317002704587),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(7534522176590839,8610882487532388),(10538825074313703,10878787173485113),(10763603109415485,11032693187150872),(0,1359848396685639),(2018175583015403,2152720621883097)]

def ruleR10LRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 10, 3, 1, 5, 4, 12]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10LRRRR : EfficientHigh.check ruleR10LRRRR boxR10LRRRR = true := by decide +kernel

theorem areaR10LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRRRR boxR10LRRRR).symm.trans geometryR10LRRRR) hit

theorem areaR10LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRRR 5 hit with left | right
  · exact areaR10LRRRL p w left
  · exact areaR10LRRRR p w right

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LRR 4 hit with left | right
  · exact areaR10LRRL p w left
  · exact areaR10LRRR p w right

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 1 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(4716158501352293,9432317002704587),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(14958332363542030,16318180760227669),(6458161865649291,8610882487532388),(10198862975142293,10878787173485113),(11032693187150872,11301783264886259),(0,1359848396685639),(1883630544147709,2152720621883097)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨19742048777258240,[5, 6, 0, 7, 10, 1]⟩,.terminal⟩,⟨⟨52315545260669696,[5, 6, 0, 9, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (638,2562,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(8610882487532388,10534777734364582),(10198862975142293,10878787173485113),(10763603109415485,11301783264886259),(1359848396685639,2719696793371278),(1883630544147709,2152720621883097)]

def boxR11L : Box := [(0,4716158501352293),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(8610882487532388,10534777734364582),(10198862975142293,10878787173485113),(10763603109415485,11032693187150872),(1359848396685639,2719696793371278),(1883630544147709,2152720621883097)]

def boxR11LL : Box := [(0,4716158501352293),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(8610882487532388,10534777734364582),(10198862975142293,10878787173485113),(10763603109415485,11032693187150872),(1359848396685639,2719696793371278),(1883630544147709,2018175583015403)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨19742048777258240,[5, 6, 0, 7, 10, 1]⟩,.terminal⟩,⟨⟨52315545260669696,[5, 6, 0, 9, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit

def boxR11LR : Box := [(0,4716158501352293),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(8610882487532388,10534777734364582),(10198862975142293,10878787173485113),(10763603109415485,11032693187150872),(1359848396685639,2719696793371278),(2018175583015403,2152720621883097)]

def boxR11LRL : Box := [(0,4716158501352293),(258209677949038070,259978237387045180),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(8610882487532388,10534777734364582),(10198862975142293,10878787173485113),(10763603109415485,11032693187150872),(1359848396685639,2719696793371278),(2018175583015403,2152720621883097)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨19742048777258240,[5, 6, 0, 7, 10, 1]⟩,.terminal⟩,⟨⟨52315545260669696,[5, 6, 0, 9, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit

def boxR11LRR : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(8610882487532388,10534777734364582),(10198862975142293,10878787173485113),(10763603109415485,11032693187150872),(1359848396685639,2719696793371278),(2018175583015403,2152720621883097)]

def boxR11LRRL : Box := [(0,2358079250676146),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(8610882487532388,10534777734364582),(10198862975142293,10878787173485113),(10763603109415485,11032693187150872),(1359848396685639,2719696793371278),(2018175583015403,2152720621883097)]

def ruleR11LRRL : FullHigh.Rule := .corner [⟨⟨50520556695476736,[5, 6, 0, 9, 7, 10, 1]⟩,.terminal⟩,⟨⟨21537037342451200,[7, 3, 4, 6, 12, 0]⟩,.terminal⟩] .done

theorem geometryR11LRRL : EfficientHigh.check ruleR11LRRL boxR11LRRL = true := by decide +kernel

theorem areaR11LRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRRL boxR11LRRL).symm.trans geometryR11LRRL) hit

def boxR11LRRR : Box := [(2358079250676146,4716158501352293),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(8610882487532388,10534777734364582),(10198862975142293,10878787173485113),(10763603109415485,11032693187150872),(1359848396685639,2719696793371278),(2018175583015403,2152720621883097)]

def boxR11LRRRL : Box := [(2358079250676146,4716158501352293),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(8610882487532388,10534777734364582),(10198862975142293,10538825074313703),(10763603109415485,11032693187150872),(1359848396685639,2719696793371278),(2018175583015403,2152720621883097)]

def ruleR11LRRRL : FullHigh.Rule := .corner [⟨⟨19742048777258240,[5, 6, 0, 7, 10, 1]⟩,.terminal⟩,⟨⟨52315545260669696,[5, 6, 0, 9, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11LRRRL : EfficientHigh.check ruleR11LRRRL boxR11LRRRL = true := by decide +kernel

theorem areaR11LRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRRRL boxR11LRRRL).symm.trans geometryR11LRRRL) hit

def boxR11LRRRR : Box := [(2358079250676146,4716158501352293),(259978237387045180,261746796825052290),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(8610882487532388,10534777734364582),(10538825074313703,10878787173485113),(10763603109415485,11032693187150872),(1359848396685639,2719696793371278),(2018175583015403,2152720621883097)]

def ruleR11LRRRR : FullHigh.Rule := .corner [⟨⟨16895792315225088,[5, 6, 0, 7, 10, 1]⟩,.terminal⟩,⟨⟨52684678649553920,[5, 6, 0, 9, 7, 10, 1]⟩,.terminal⟩,⟨⟨2477123073148928,[0, 7, 3, 4, 12]⟩,.terminal⟩] (.branch (2,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done))

theorem geometryR11LRRRR : EfficientHigh.check ruleR11LRRRR boxR11LRRRR = true := by decide +kernel

theorem areaR11LRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRRRR boxR11LRRRR).symm.trans geometryR11LRRRR) hit

theorem areaR11LRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRRR 5 hit with left | right
  · exact areaR11LRRRL p w left
  · exact areaR11LRRRR p w right

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LRR 0 hit with left | right
  · exact areaR11LRRL p w left
  · exact areaR11LRRR p w right

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 1 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,4716158501352293),(258209677949038070,261746796825052290),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(8610882487532388,10534777734364582),(10198862975142293,10878787173485113),(11032693187150872,11301783264886259),(1359848396685639,2719696793371278),(1883630544147709,2152720621883097)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨19742048777258240,[5, 6, 0, 7, 10, 1]⟩,.terminal⟩,⟨⟨52315545260669696,[5, 6, 0, 9, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (638,2567,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(258209677949038070,261746796825052290),(0,3537118876014220),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,2358079250676146),(258209677949038070,261746796825052290),(0,3537118876014220),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(0,2358079250676146),(258209677949038070,259978237387045180),(0,3537118876014220),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨6253409340893440,[2, 3, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨15592517946255616,[1, 11, 5, 4, 6, 12, 0, 9, 7]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨33770778911593728,[1, 11, 5, 4, 6, 12, 0, 9, 7, 10]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 3 6 true (.side 10 true) .terminal .terminal))⟩,⟨⟨91284342341888,[2, 3, 1, 5, 6, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨14732177338648576,[5, 12, 0, 9, 7, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1617426158194688,[2, 3, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit

def boxR12LR : Box := [(0,2358079250676146),(259978237387045180,261746796825052290),(0,3537118876014220),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def boxR12LRL : Box := [(0,2358079250676146),(259978237387045180,261746796825052290),(0,3537118876014220),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(12916323731298582,13992684042240130),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 10, 3, 5, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit

def boxR12LRR : Box := [(0,2358079250676146),(259978237387045180,261746796825052290),(0,3537118876014220),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(13992684042240130,15069044353181679),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨6253409340893440,[2, 3, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨15592517946255616,[1, 11, 5, 4, 6, 12, 0, 9, 7]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨33770778911593728,[1, 11, 5, 4, 6, 12, 0, 9, 7, 10]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 3 6 true (.side 10 true) .terminal .terminal))⟩,⟨⟨91284342341888,[2, 3, 1, 5, 6, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨14732177338648576,[5, 12, 0, 9, 7, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1617426158194688,[2, 3, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 6 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(2358079250676146,4716158501352293),(258209677949038070,261746796825052290),(0,3537118876014220),(19037877553598947,21757574346970226),(8610882487532388,10763603109415485),(16318180760227669,19037877553598947),(12916323731298582,15069044353181679),(2719696793371278,5439393586742556),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨6253409340893440,[2, 3, 1, 11, 5, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨15592517946255616,[1, 11, 5, 4, 6, 12, 0, 9, 7]⟩,(.cut 0 5 true (.side 11 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩,⟨⟨33770778911593728,[1, 11, 5, 4, 6, 12, 0, 9, 7, 10]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 3 6 true (.side 10 true) .terminal .terminal))⟩,⟨⟨91284342341888,[2, 3, 1, 5, 6, 12, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩,⟨⟨14732177338648576,[5, 12, 0, 9, 7, 3]⟩,(.cut 0 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨1617426158194688,[2, 3, 1, 5, 6, 0]⟩,(.cut 0 3 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 0 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (638,2906,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,4716158501352293),(259536097527543402,259978237387045180),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(9441978924495160,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15338134430917066),(2719696793371278,4819431664918437),(3119361716686854,4305441243766194)]

def boxR13L : Box := [(0,4716158501352293),(259536097527543402,259978237387045180),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(9441978924495160,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15203589392049372),(2719696793371278,4819431664918437),(3119361716686854,4305441243766194)]

def boxR13LL : Box := [(0,2358079250676146),(259536097527543402,259978237387045180),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(9441978924495160,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15203589392049372),(2719696793371278,4819431664918437),(3119361716686854,4305441243766194)]

def boxR13LLL : Box := [(0,1179039625338073),(259536097527543402,259978237387045180),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(9441978924495160,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15203589392049372),(2719696793371278,4819431664918437),(3119361716686854,4305441243766194)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 3, 11, 5, 6, 12]⟩,(.cut 0 3 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit

def boxR13LLR : Box := [(1179039625338073,2358079250676146),(259536097527543402,259978237387045180),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(9441978924495160,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15203589392049372),(2719696793371278,4819431664918437),(3119361716686854,4305441243766194)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 3, 5, 6, 12]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 0 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(2358079250676146,4716158501352293),(259536097527543402,259978237387045180),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(9441978924495160,10763603109415485),(16318180760227669,17678029156913308),(15069044353181679,15203589392049372),(2719696793371278,4819431664918437),(3119361716686854,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 3, 5, 6, 12]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 0 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,4716158501352293),(259536097527543402,259978237387045180),(3537118876014220,7074237752028440),(19037877553598947,20397725950284586),(9441978924495160,10763603109415485),(16318180760227669,17678029156913308),(15203589392049372,15338134430917066),(2719696793371278,4819431664918437),(3119361716686854,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨46508085459081216,[0, 1, 5, 4, 6]⟩,.terminal⟩,⟨⟨2617568754292480,[2, 1, 5, 4, 6, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩,⟨⟨22931939824554240,[0, 3, 5, 4, 6]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (638,2914,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,10611356628042660),(19037877553598947,20209394601211194),(10763603109415485,11432691737126845),(17678029156913308,18357953355256127),(15069044353181679,15607224508652453),(2719696793371278,4079545190056917),(2152720621883097,4305441243766194)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 5, 4, 6]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (638,2948,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,4716158501352293),(259978237387045180,261746796825052290),(7074237752028440,10611356628042660),(19037877553598947,20206507973994034),(10763603109415485,11328173638126711),(17678029156913308,18357953355256127),(15069044353181679,15607224508652453),(4079545190056917,4903445054959137),(2152720621883097,4305441243766194)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 1, 3, 11, 5, 4, 6]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (638,2948,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0638B000
