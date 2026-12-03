import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0783B007
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00L : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,8842797190035550),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(8842797190035550,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(11790396253380733,12969435878718806),(438602740625763297,445676978377791737),(8842797190035550,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00RLL : Box := [(11790396253380733,12969435878718806),(438602740625763297,445676978377791737),(8842797190035550,9727076909039105),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit

def boxR00RLR : Box := [(11790396253380733,12969435878718806),(438602740625763297,445676978377791737),(9727076909039105,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00RLRL : Box := [(11790396253380733,12969435878718806),(438602740625763297,442139859501777517),(9727076909039105,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRL : EfficientHigh.check ruleR00RLRL boxR00RLRL = true := by decide +kernel

theorem areaR00RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRL boxR00RLRL).symm.trans geometryR00RLRL) hit

def boxR00RLRR : Box := [(11790396253380733,12969435878718806),(442139859501777517,445676978377791737),(9727076909039105,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00RLRRL : Box := [(11790396253380733,12379916066049769),(442139859501777517,445676978377791737),(9727076909039105,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00RLRRLL : Box := [(11790396253380733,12379916066049769),(442139859501777517,445676978377791737),(9727076909039105,10169216768540882),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00RLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRRLL : EfficientHigh.check ruleR00RLRRLL boxR00RLRRLL = true := by decide +kernel

theorem areaR00RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRLL boxR00RLRRLL).symm.trans geometryR00RLRRLL) hit

def boxR00RLRRLR : Box := [(11790396253380733,12379916066049769),(442139859501777517,445676978377791737),(10169216768540882,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00RLRRLRL : Box := [(11790396253380733,12379916066049769),(442139859501777517,445676978377791737),(10169216768540882,10611356628042660),(-20397725950284588,-19717801751941769),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00RLRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRRLRL : EfficientHigh.check ruleR00RLRRLRL boxR00RLRRLRL = true := by decide +kernel

theorem areaR00RLRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRLRL boxR00RLRRLRL).symm.trans geometryR00RLRRLRL) hit

def boxR00RLRRLRR : Box := [(11790396253380733,12379916066049769),(442139859501777517,445676978377791737),(10169216768540882,10611356628042660),(-19717801751941769,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00RLRRLRRL : Box := [(11790396253380733,12379916066049769),(442139859501777517,445676978377791737),(10169216768540882,10611356628042660),(-19717801751941769,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-14958332363542032),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR00RLRRLRRLL : Box := [(11790396253380733,12379916066049769),(442139859501777517,445676978377791737),(10169216768540882,10611356628042660),(-19717801751941769,-19037877553598949),(10763603109415485,11839963420357033),(-16318180760227671,-14958332363542032),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00RLRRLRRLL : FullHigh.Rule := .corner [⟨⟨41110505053178624,[4, 9, 2, 10, 1, 11]⟩,.terminal⟩,⟨⟨30947088984749312,[4, 9, 2, 6, 1, 11]⟩,.terminal⟩] (.branch (2,1) (.branch (1,1) .done .done) .done)

theorem geometryR00RLRRLRRLL : EfficientHigh.check ruleR00RLRRLRRLL boxR00RLRRLRRLL = true := by decide +kernel

theorem areaR00RLRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRLRRLL boxR00RLRRLRRLL).symm.trans geometryR00RLRRLRRLL) hit

def boxR00RLRRLRRLR : Box := [(11790396253380733,12379916066049769),(442139859501777517,445676978377791737),(10169216768540882,10611356628042660),(-19717801751941769,-19037877553598949),(11839963420357033,12916323731298582),(-16318180760227671,-14958332363542032),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00RLRRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 11, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRRLRRLR : EfficientHigh.check ruleR00RLRRLRRLR boxR00RLRRLRRLR = true := by decide +kernel

theorem areaR00RLRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRLRRLR boxR00RLRRLRRLR).symm.trans geometryR00RLRRLRRLR) hit

theorem areaR00RLRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRRLRRL 4 hit with left | right
  · exact areaR00RLRRLRRLL p w left
  · exact areaR00RLRRLRRLR p w right

def boxR00RLRRLRRR : Box := [(11790396253380733,12379916066049769),(442139859501777517,445676978377791737),(10169216768540882,10611356628042660),(-19717801751941769,-19037877553598949),(10763603109415485,12916323731298582),(-14958332363542032,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00RLRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRRLRRR : EfficientHigh.check ruleR00RLRRLRRR boxR00RLRRLRRR = true := by decide +kernel

theorem areaR00RLRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRLRRR boxR00RLRRLRRR).symm.trans geometryR00RLRRLRRR) hit

theorem areaR00RLRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRRLRR 5 hit with left | right
  · exact areaR00RLRRLRRL p w left
  · exact areaR00RLRRLRRR p w right

theorem areaR00RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRRLR 3 hit with left | right
  · exact areaR00RLRRLRL p w left
  · exact areaR00RLRRLRR p w right

theorem areaR00RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRRL 2 hit with left | right
  · exact areaR00RLRRLL p w left
  · exact areaR00RLRRLR p w right

def boxR00RLRRR : Box := [(12379916066049769,12969435878718806),(442139859501777517,445676978377791737),(9727076909039105,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RLRRR : EfficientHigh.check ruleR00RLRRR boxR00RLRRR = true := by decide +kernel

theorem areaR00RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLRRR boxR00RLRRR).symm.trans geometryR00RLRRR) hit

theorem areaR00RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLRR 0 hit with left | right
  · exact areaR00RLRRL p w left
  · exact areaR00RLRRR p w right

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RLR 1 hit with left | right
  · exact areaR00RLRL p w left
  · exact areaR00RLRR p w right

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(12969435878718806,14148475504056880),(438602740625763297,445676978377791737),(8842797190035550,10611356628042660),(-20397725950284588,-19037877553598949),(10763603109415485,12916323731298582),(-16318180760227671,-13598483966856393),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 0 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (783,3806,10,0) = some boxR00 := by native_decide

def boxR01 : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,10611356628042660),(-20397725950284588,-19037877553598949),(11025152720222773,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(7074237752028440,8842797190035550),(-20397725950284588,-19037877553598949),(11025152720222773,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(11790396253380733,14148475504056880),(438602740625763297,445676978377791737),(8842797190035550,10611356628042660),(-20397725950284588,-19037877553598949),(11025152720222773,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(11790396253380733,12969435878718806),(438602740625763297,445676978377791737),(8842797190035550,10611356628042660),(-20397725950284588,-19037877553598949),(11025152720222773,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 7, 8]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(12969435878718806,14148475504056880),(438602740625763297,445676978377791737),(8842797190035550,10611356628042660),(-20397725950284588,-19037877553598949),(11025152720222773,12916323731298582),(-13598483966856393,-10878787173485114),(12916323731298582,15069044353181679),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[10, 1, 11, 4, 9, 2]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (783,3806,12,0) = some boxR01 := by native_decide

def boxR02 : Box := [(11790396253380733,12969435878718806),(435065621749749076,438602740625763297),(9727076909039105,10611356628042660),(-17678029156913310,-16318180760227671),(9049667118363185,10763603109415485),(-19037877553598949,-16318180760227671),(12916323731298582,13944240442344373),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4, 8]⟩,.terminal⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (783,3869,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR03L : Box := [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,8842797190035550),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[12, 9, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(8842797190035550,10611356628042660),(-17678029156913310,-16318180760227671),(8610882487532388,10763603109415485),(-13598483966856393,-10878787173485114),(10763603109415485,12916323731298582),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (783,3869,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(11790396253380733,14148475504056880),(431528502873734856,438602740625763297),(7074237752028440,10611356628042660),(-17678029156913310,-16318180760227671),(9340498053083725,10763603109415485),(-13598483966856393,-10878787173485114),(12916323731298582,13981543938201868),(-6799241983428197,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 7, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (783,3869,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(11790396253380733,12969435878718806),(435065621749749076,438602740625763297),(9727076909039105,10611356628042660),(-14958332363542032,-13598483966856393),(8632425546421907,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,13963816328916657),(-6799241983428197,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 11, 4, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (783,3978,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(11790396253380733,12969435878718806),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-13598483966856393,-12656603662803917),(12916323731298582,13496417627493399),(-14708371595439878,-13598483966856393),(15069044353181679,15951262770810601),(-6119317785085377,-5439393586742557),(3229080932824645,3767261088295419)]

def boxR06L : Box := [(11790396253380733,12969435878718806),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-13598483966856393,-12656603662803917),(12916323731298582,13496417627493399),(-14708371595439878,-13598483966856393),(15069044353181679,15951262770810601),(-6119317785085377,-5439393586742557),(3229080932824645,3498171010560032)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨19468127458975232,[12, 9, 0, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨17138503810713344,[12, 9, 0, 2, 1, 4]⟩,.terminal⟩,⟨⟨35450962768239360,[9, 1, 4, 8, 12]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(11790396253380733,12969435878718806),(431528502873734856,435065621749749076),(7074237752028440,10611356628042660),(-13598483966856393,-12656603662803917),(12916323731298582,13496417627493399),(-14708371595439878,-13598483966856393),(15069044353181679,15951262770810601),(-6119317785085377,-5439393586742557),(3498171010560032,3767261088295419)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨20631917525517568,[12, 9, 0, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5954242934099456,[12, 9, 0, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨45471433578310912,[4, 12, 9, 0, 2, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (783,4007,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(11790396253380733,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(12916323731298582,13841521621467366),(-13598483966856393,-10878787173485114),(12916323731298582,14946074466076254),(-6799241983428197,-5439393586742557),(3229080932824645,4305441243766194)]

def boxR07L : Box := [(11790396253380733,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(12916323731298582,13841521621467366),(-13598483966856393,-10878787173485114),(12916323731298582,14946074466076254),(-6799241983428197,-5439393586742557),(3229080932824645,3767261088295419)]

def boxR07LL : Box := [(11790396253380733,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(12916323731298582,13841521621467366),(-13598483966856393,-10878787173485114),(12916323731298582,14946074466076254),(-6799241983428197,-6119317785085377),(3229080932824645,3767261088295419)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨20631917525517568,[12, 9, 0, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5954242934099456,[12, 9, 0, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨45471433578310912,[4, 12, 9, 0, 2, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit

def boxR07LR : Box := [(11790396253380733,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(12916323731298582,13841521621467366),(-13598483966856393,-10878787173485114),(12916323731298582,14946074466076254),(-6119317785085377,-5439393586742557),(3229080932824645,3767261088295419)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 1, 11, 7, 4, 8, 12]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(11790396253380733,14148475504056880),(445676978377791737,452751216129820178),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(12916323731298582,13841521621467366),(-13598483966856393,-10878787173485114),(12916323731298582,14946074466076254),(-6799241983428197,-5439393586742557),(3767261088295419,4305441243766194)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨20631917525517568,[12, 9, 0, 2, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨5954242934099456,[12, 9, 0, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩,⟨⟨45471433578310912,[4, 12, 9, 0, 2, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (783,4007,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(11790396253380733,14148475504056880),(442139859501777517,445676978377791737),(12379916066049770,13264195785053325),(-21757574346970227,-20397725950284588),(9687242798473936,10011656174895854),(-17678029156913310,-16318180760227671),(10776688047916832,12118788839334916),(-8159090380113836,-6799241983428197),(538180155470774,1076360310941548)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 7, 4, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (783,4227,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(3229080932824645,3712126940793240),(-21757574346970227,-16318180760227671),(5174405387547778,6449977564118464),(-8159090380113836,-5439393586742557),(0,3398620201804904)]

def boxR09L : Box := [(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(3229080932824645,3712126940793240),(-21757574346970227,-19037877553598949),(5174405387547778,6449977564118464),(-8159090380113836,-5439393586742557),(0,3398620201804904)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 11, 4, 8]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(3229080932824645,3712126940793240),(-19037877553598949,-16318180760227671),(5174405387547778,6449977564118464),(-8159090380113836,-5439393586742557),(0,3398620201804904)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 5 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (783,4770,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(16506554754733027,18864634005409174),(445676978377791737,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10L : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10LL : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(2152720621883097,3229080932824645),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10LLL : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(2152720621883097,2690900777353871),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 7, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) .done .done)

theorem geometryR10LLL : EfficientHigh.check ruleR10LLL boxR10LLL = true := by decide +kernel

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLL boxR10LLL).symm.trans geometryR10LLL) hit

def boxR10LLR : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(2690900777353871,3229080932824645),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR10LLRL : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(2690900777353871,3229080932824645),(-16318180760227671,-13598483966856393),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 7, 8, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LLRL : EfficientHigh.check ruleR10LLRL boxR10LLRL = true := by decide +kernel

theorem areaR10LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLRL boxR10LLRL).symm.trans geometryR10LLRL) hit

def boxR10LLRR : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(2690900777353871,3229080932824645),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 10, 1, 7, 8, 4, 12]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10LLRR : EfficientHigh.check ruleR10LLRR boxR10LLRR = true := by decide +kernel

theorem areaR10LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLRR boxR10LLRR).symm.trans geometryR10LLRR) hit

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LLR 5 hit with left | right
  · exact areaR10LLRL p w left
  · exact areaR10LLRR p w right

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 4 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(16506554754733027,17685594380071100),(445676978377791737,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(3229080932824645,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 7, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 4 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(17685594380071100,18864634005409174),(445676978377791737,452751216129820178),(0,7074237752028440),(-21757574346970227,-16318180760227671),(2152720621883097,4305441243766194),(-16318180760227671,-10878787173485114),(4305441243766194,8610882487532388),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (783,4770,9,0) = some boxR10 := by native_decide

def boxR11 : Box := [(14148475504056880,16506554754733027),(442139859501777517,445676978377791737),(7074237752028440,10611356628042660),(-19037877553598949,-17678029156913310),(4801292606771268,6458161865649291),(-16318180760227671,-13598483966856393),(8610882487532388,9520853887505018),(-8159090380113836,-6799241983428197),(0,2152720621883097)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 10, 1, 7, 8, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (783,4781,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(14148475504056880,16506554754733027),(438602740625763297,445676978377791737),(10611356628042660,14148475504056880),(-16318180760227671,-13598483966856393),(4305441243766194,6458161865649291),(-13598483966856393,-10878787173485114),(8610882487532388,10209233053716270),(-7479166181771017,-6799241983428197),(0,1076360310941548)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 7, 8, 12]⟩,.terminal⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (783,4787,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(16506554754733027,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,11219856662768898),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13L : Box := [(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,11219856662768898),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR13LL : Box := [(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,5381801554707742),(-10878787173485114,-5439393586742557),(8610882487532388,11219856662768898),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 7, 8, 4, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit

def boxR13LR : Box := [(16506554754733027,17685594380071100),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(5381801554707742,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,11219856662768898),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 7, 8, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 4 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(17685594380071100,18864634005409174),(438602740625763297,445676978377791737),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(8610882487532388,11219856662768898),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 0 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (783,4807,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(16506554754733027,18864634005409174),(424454265121706416,431528502873734856),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def boxR14L : Box := [(16506554754733027,17685594380071100),(424454265121706416,431528502873734856),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 8]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(17685594380071100,18864634005409174),(424454265121706416,431528502873734856),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(6458161865649291,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(-8159090380113836,-5439393586742557),(0,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 0 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (783,4815,12,0) = some boxR14 := by native_decide

def boxR15 : Box := [(14148475504056880,15327515129394953),(435065621749749076,438602740625763297),(5305678314021330,7074237752028440),(-19037877553598949,-16318180760227671),(9687242798473936,10763603109415485),(-16318180760227671,-13598483966856393),(12916323731298582,13371585772158033),(-6119317785085377,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 11, 7, 8, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (783,4858,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0783B007
