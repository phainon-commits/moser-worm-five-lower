import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0898B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-19037877553598949,-16318180760227671),(-11402238756734536,-8610882487532389),(-8159090380113836,-5439393586742557),(0,2152720621883097)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (898,1647,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def boxR01RLL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(219301370312881648,221069929750888758),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit

def boxR01RLR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def boxR01RLRL : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def boxR01RLRLL : Box := [(56593902016227524,66026219018932111),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def boxR01RLRLLL : Box := [(56593902016227524,61310060517579817),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR01RLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 8, 10]⟩,.terminal⟩] (.branch (0,0) .done (.branch (1,0) (.branch (1,1) (.branch (1,3) .done .done) .done) .done))

theorem geometryR01RLRLLL : EfficientHigh.check ruleR01RLRLLL boxR01RLRLLL = true := by decide +kernel

theorem areaR01RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLLL boxR01RLRLLL).symm.trans geometryR01RLRLLL) hit

def boxR01RLRLLR : Box := [(61310060517579817,66026219018932111),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR01RLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR01RLRLLR : EfficientHigh.check ruleR01RLRLLR boxR01RLRLLR = true := by decide +kernel

theorem areaR01RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLLR boxR01RLRLLR).symm.trans geometryR01RLRLLR) hit

theorem areaR01RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRLL 0 hit with left | right
  · exact areaR01RLRLLL p w left
  · exact areaR01RLRLLR p w right

def boxR01RLRLR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR01RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR01RLRLR : EfficientHigh.check ruleR01RLRLR boxR01RLRLR = true := by decide +kernel

theorem areaR01RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRLR boxR01RLRLR).symm.trans geometryR01RLRLR) hit

theorem areaR01RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLRL 0 hit with left | right
  · exact areaR01RLRLL p w left
  · exact areaR01RLRLR p w right

def boxR01RLRR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(221069929750888758,222838489188895868),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR01RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 8, 10]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01RLRR : EfficientHigh.check ruleR01RLRR boxR01RLRR = true := by decide +kernel

theorem areaR01RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLRR boxR01RLRR).symm.trans geometryR01RLRR) hit

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RLR 5 hit with left | right
  · exact areaR01RLRL p w left
  · exact areaR01RLRR p w right

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 2 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(56593902016227524,75458536021636699),(339563412097365133,353711887601422013),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-8610882487532389,0),(-10878787173485114,0),(3229080932824645,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 8 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (898,2118,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(219301370312881648,222838489188895868),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1434097442302245),(-10878787173485114,0),(2152720621883097,4305441243766194)]

def boxR02L : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(219301370312881648,222838489188895868),(-10878787173485114,0),(-6458161865649292,-5381801554707744),(-10878787173485114,0),(-8610882487532389,-1434097442302245),(-10878787173485114,0),(2152720621883097,4305441243766194)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(219301370312881648,222838489188895868),(-10878787173485114,0),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1434097442302245),(-10878787173485114,0),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(219301370312881648,222838489188895868),(-10878787173485114,0),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1434097442302245),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def boxR02RLL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(219301370312881648,221069929750888758),(-10878787173485114,0),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1434097442302245),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR02RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR02RLL : EfficientHigh.check ruleR02RLL boxR02RLL = true := by decide +kernel

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLL boxR02RLL).symm.trans geometryR02RLL) hit

def boxR02RLR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(221069929750888758,222838489188895868),(-10878787173485114,0),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1434097442302245),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def boxR02RLRL : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(221069929750888758,222838489188895868),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1434097442302245),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def boxR02RLRLL : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(221069929750888758,222838489188895868),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1434097442302245),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def boxR02RLRLLL : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(221069929750888758,222838489188895868),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1434097442302245),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR02RLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 8, 10]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,0) .done .done) .done)

theorem geometryR02RLRLLL : EfficientHigh.check ruleR02RLRLLL boxR02RLRLLL = true := by decide +kernel

theorem areaR02RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLL boxR02RLRLLL).symm.trans geometryR02RLRLLL) hit

def boxR02RLRLLR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(221069929750888758,222838489188895868),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1434097442302245),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR02RLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR02RLRLLR : EfficientHigh.check ruleR02RLRLLR boxR02RLRLLR = true := by decide +kernel

theorem areaR02RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLLR boxR02RLRLLR).symm.trans geometryR02RLRLLR) hit

theorem areaR02RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRLL 0 hit with left | right
  · exact areaR02RLRLLL p w left
  · exact areaR02RLRLLR p w right

def boxR02RLRLR : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(221069929750888758,222838489188895868),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1434097442302245),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR02RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR02RLRLR : EfficientHigh.check ruleR02RLRLR boxR02RLRLR = true := by decide +kernel

theorem areaR02RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRLR boxR02RLRLR).symm.trans geometryR02RLRLR) hit

theorem areaR02RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRL 0 hit with left | right
  · exact areaR02RLRLL p w left
  · exact areaR02RLRLR p w right

def boxR02RLRR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(221069929750888758,222838489188895868),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1434097442302245),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def boxR02RLRRL : Box := [(56593902016227524,66026219018932111),(353711887601422013,367860363105478894),(221069929750888758,222838489188895868),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1434097442302245),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def boxR02RLRRLL : Box := [(56593902016227524,61310060517579817),(353711887601422013,367860363105478894),(221069929750888758,222838489188895868),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1434097442302245),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def boxR02RLRRLLL : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(221069929750888758,222838489188895868),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1434097442302245),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def boxR02RLRRLLLL : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(221069929750888758,222838489188895868),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-1434097442302245),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR02RLRRLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 1, 8, 10]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR02RLRRLLLL : EfficientHigh.check ruleR02RLRRLLLL boxR02RLRRLLLL = true := by decide +kernel

theorem areaR02RLRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRLLLL boxR02RLRRLLLL).symm.trans geometryR02RLRRLLLL) hit

def boxR02RLRRLLLR : Box := [(56593902016227524,58951981266903670),(353711887601422013,367860363105478894),(221069929750888758,222838489188895868),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-1434097442302245),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR02RLRRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 7, 1, 8, 10]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02RLRRLLLR : EfficientHigh.check ruleR02RLRRLLLR boxR02RLRRLLLR = true := by decide +kernel

theorem areaR02RLRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRLLLR boxR02RLRRLLLR).symm.trans geometryR02RLRRLLLR) hit

theorem areaR02RLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRRLLL 5 hit with left | right
  · exact areaR02RLRRLLLL p w left
  · exact areaR02RLRRLLLR p w right

def boxR02RLRRLLR : Box := [(58951981266903670,61310060517579817),(353711887601422013,367860363105478894),(221069929750888758,222838489188895868),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1434097442302245),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR02RLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR02RLRRLLR : EfficientHigh.check ruleR02RLRRLLR boxR02RLRRLLR = true := by decide +kernel

theorem areaR02RLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRLLR boxR02RLRRLLR).symm.trans geometryR02RLRRLLR) hit

theorem areaR02RLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRRLL 0 hit with left | right
  · exact areaR02RLRRLLL p w left
  · exact areaR02RLRRLLR p w right

def boxR02RLRRLR : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(221069929750888758,222838489188895868),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1434097442302245),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR02RLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR02RLRRLR : EfficientHigh.check ruleR02RLRRLR boxR02RLRRLR = true := by decide +kernel

theorem areaR02RLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRLR boxR02RLRRLR).symm.trans geometryR02RLRRLR) hit

theorem areaR02RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRRL 0 hit with left | right
  · exact areaR02RLRRLL p w left
  · exact areaR02RLRRLR p w right

def boxR02RLRRR : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(221069929750888758,222838489188895868),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1434097442302245),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR02RLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR02RLRRR : EfficientHigh.check ruleR02RLRRR boxR02RLRRR = true := by decide +kernel

theorem areaR02RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RLRRR boxR02RLRRR).symm.trans geometryR02RLRRR) hit

theorem areaR02RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLRR 0 hit with left | right
  · exact areaR02RLRRL p w left
  · exact areaR02RLRRR p w right

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RLR 3 hit with left | right
  · exact areaR02RLRL p w left
  · exact areaR02RLRR p w right

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(56593902016227524,75458536021636699),(353711887601422013,367860363105478894),(219301370312881648,222838489188895868),(-10878787173485114,0),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-8610882487532389,-1434097442302245),(-10878787173485114,0),(3229080932824645,4305441243766194)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 8 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (898,2118,6,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-14206590613021423,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]

def boxR03L : Box := [(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,0),(-14206590613021423,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-14206590613021423,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-14206590613021423,-8610882487532389),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def boxR03RLL : Box := [(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(219301370312881648,221069929750888758),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-14206590613021423,-8610882487532389),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit

def boxR03RLR : Box := [(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(221069929750888758,222838489188895868),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-14206590613021423,-8610882487532389),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 6, 7, 1, 8, 10]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,0) .done (.branch (2,0) .done (.branch (0,3) .done (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done (.branch (0,1) .done .done))) .done)))) .done)

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-14206590613021423,-8610882487532389),(-10878787173485114,0),(3229080932824645,4305441243766194)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (898,2118,10,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,75458536021636699),(382008838609535774,396157314113592655),(219301370312881648,222838489188895868),(-10878787173485114,-3639992965705631),(-6458161865649292,-4305441243766195),(-18114552080011241,-10878787173485114),(-13215671153058466,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 10]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (898,2118,12,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-10878787173485114,0),(-6458161865649292,-4305441243766195),(-10878787173485114,0),(-16042208101397751,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]

def boxR05L : Box := [(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-10878787173485114,0),(-6458161865649292,-5381801554707744),(-10878787173485114,0),(-16042208101397751,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-10878787173485114,0),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-16042208101397751,-8610882487532389),(-10878787173485114,0),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-10878787173485114,0),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-16042208101397751,-8610882487532389),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def boxR05RLL : Box := [(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(219301370312881648,221069929750888758),(-10878787173485114,0),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-16042208101397751,-8610882487532389),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit

def boxR05RLR : Box := [(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(221069929750888758,222838489188895868),(-10878787173485114,0),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-16042208101397751,-8610882487532389),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def boxR05RLRL : Box := [(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(221069929750888758,222838489188895868),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-16042208101397751,-8610882487532389),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def boxR05RLRLL : Box := [(56593902016227524,66026219018932111),(367860363105478894,382008838609535774),(221069929750888758,222838489188895868),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-16042208101397751,-8610882487532389),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def boxR05RLRLLL : Box := [(56593902016227524,61310060517579817),(367860363105478894,382008838609535774),(221069929750888758,222838489188895868),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-16042208101397751,-8610882487532389),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def boxR05RLRLLLL : Box := [(56593902016227524,58951981266903670),(367860363105478894,382008838609535774),(221069929750888758,222838489188895868),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-16042208101397751,-8610882487532389),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR05RLRLLLL : FullHigh.Rule := .corner [⟨⟨55103877066585856,[0, 2, 1, 10]⟩,.terminal⟩,⟨⟨16953716971342080,[0, 6, 7, 1, 4, 10]⟩,.terminal⟩] .done

theorem geometryR05RLRLLLL : EfficientHigh.check ruleR05RLRLLLL boxR05RLRLLLL = true := by decide +kernel

theorem areaR05RLRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRLLLL boxR05RLRLLLL).symm.trans geometryR05RLRLLLL) hit

def boxR05RLRLLLR : Box := [(58951981266903670,61310060517579817),(367860363105478894,382008838609535774),(221069929750888758,222838489188895868),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-16042208101397751,-8610882487532389),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR05RLRLLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR05RLRLLLR : EfficientHigh.check ruleR05RLRLLLR boxR05RLRLLLR = true := by decide +kernel

theorem areaR05RLRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRLLLR boxR05RLRLLLR).symm.trans geometryR05RLRLLLR) hit

theorem areaR05RLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLRLLL 0 hit with left | right
  · exact areaR05RLRLLLL p w left
  · exact areaR05RLRLLLR p w right

def boxR05RLRLLR : Box := [(61310060517579817,66026219018932111),(367860363105478894,382008838609535774),(221069929750888758,222838489188895868),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-16042208101397751,-8610882487532389),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR05RLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR05RLRLLR : EfficientHigh.check ruleR05RLRLLR boxR05RLRLLR = true := by decide +kernel

theorem areaR05RLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRLLR boxR05RLRLLR).symm.trans geometryR05RLRLLR) hit

theorem areaR05RLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLRLL 0 hit with left | right
  · exact areaR05RLRLLL p w left
  · exact areaR05RLRLLR p w right

def boxR05RLRLR : Box := [(66026219018932111,75458536021636699),(367860363105478894,382008838609535774),(221069929750888758,222838489188895868),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-16042208101397751,-8610882487532389),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR05RLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR05RLRLR : EfficientHigh.check ruleR05RLRLR boxR05RLRLR = true := by decide +kernel

theorem areaR05RLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRLR boxR05RLRLR).symm.trans geometryR05RLRLR) hit

theorem areaR05RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLRL 0 hit with left | right
  · exact areaR05RLRLL p w left
  · exact areaR05RLRLR p w right

def boxR05RLRR : Box := [(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(221069929750888758,222838489188895868),(-5439393586742557,0),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-16042208101397751,-8610882487532389),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR05RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 6, 2, 7, 1, 10]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05RLRR : EfficientHigh.check ruleR05RLRR boxR05RLRR = true := by decide +kernel

theorem areaR05RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLRR boxR05RLRR).symm.trans geometryR05RLRR) hit

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLR 3 hit with left | right
  · exact areaR05RLRL p w left
  · exact areaR05RLRR p w right

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(56593902016227524,75458536021636699),(367860363105478894,382008838609535774),(219301370312881648,222838489188895868),(-10878787173485114,0),(-5381801554707744,-4305441243766195),(-10878787173485114,0),(-16042208101397751,-8610882487532389),(-10878787173485114,0),(3229080932824645,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (898,2118,13,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-11993360347120916,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(56593902016227524,57772941641565597),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-11993360347120916,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-11993360347120916,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-5381801554707744),(-16318180760227671,-10878787173485114),(-11993360347120916,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 9, 10]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5381801554707744,-4305441243766195),(-16318180760227671,-10878787173485114),(-11993360347120916,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5381801554707744,-4843621399236970),(-16318180760227671,-10878787173485114),(-11993360347120916,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06RRLL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-11993360347120916,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06RRLLL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-11993360347120916,-8610882487532389),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR06RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 1, 9, 10]⟩,.terminal⟩] .done

theorem geometryR06RRLLL : EfficientHigh.check ruleR06RRLLL boxR06RRLLL = true := by decide +kernel

theorem areaR06RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLL boxR06RRLLL).symm.trans geometryR06RRLLL) hit

def boxR06RRLLR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-11993360347120916,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06RRLLRL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-11993360347120916,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06RRLLRLL : Box := [(57772941641565597,58362461454234633),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-11993360347120916,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RRLLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RRLLRLL : EfficientHigh.check ruleR06RRLLRLL boxR06RRLLRLL = true := by decide +kernel

theorem areaR06RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRLL boxR06RRLLRLL).symm.trans geometryR06RRLLRLL) hit

def boxR06RRLLRLR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-11993360347120916,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06RRLLRLRL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-11993360347120916,-10302121417326653),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RRLLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 6, 7, 1, 9, 10, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR06RRLLRLRL : EfficientHigh.check ruleR06RRLLRLRL boxR06RRLLRLRL = true := by decide +kernel

theorem areaR06RRLLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRLRL boxR06RRLLRLRL).symm.trans geometryR06RRLLRLRL) hit

def boxR06RRLLRLRR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-10302121417326653,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RRLLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 9, 8, 10, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLLRLRR : EfficientHigh.check ruleR06RRLLRLRR boxR06RRLLRLRR = true := by decide +kernel

theorem areaR06RRLLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRLRR boxR06RRLLRLRR).symm.trans geometryR06RRLLRLRR) hit

theorem areaR06RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLRLR 6 hit with left | right
  · exact areaR06RRLLRLRL p w left
  · exact areaR06RRLLRLRR p w right

theorem areaR06RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLRL 0 hit with left | right
  · exact areaR06RRLLRLL p w left
  · exact areaR06RRLLRLR p w right

def boxR06RRLLRR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-11993360347120916,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06RRLLRRL : Box := [(57772941641565597,58362461454234633),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-11993360347120916,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RRLLRRL : EfficientHigh.check ruleR06RRLLRRL boxR06RRLLRRL = true := by decide +kernel

theorem areaR06RRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRRL boxR06RRLLRRL).symm.trans geometryR06RRLLRRL) hit

def boxR06RRLLRRR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-11993360347120916,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06RRLLRRRL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-11993360347120916,-10302121417326653),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RRLLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 7, 1, 9, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RRLLRRRL : EfficientHigh.check ruleR06RRLLRRRL boxR06RRLLRRRL = true := by decide +kernel

theorem areaR06RRLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRRRL boxR06RRLLRRRL).symm.trans geometryR06RRLLRRRL) hit

def boxR06RRLLRRRR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-5381801554707744,-4843621399236970),(-16318180760227671,-13598483966856393),(-10302121417326653,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RRLLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 9, 8, 10]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06RRLLRRRR : EfficientHigh.check ruleR06RRLLRRRR boxR06RRLLRRRR = true := by decide +kernel

theorem areaR06RRLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLLRRRR boxR06RRLLRRRR).symm.trans geometryR06RRLLRRRR) hit

theorem areaR06RRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLRRR 6 hit with left | right
  · exact areaR06RRLLRRRL p w left
  · exact areaR06RRLLRRRR p w right

theorem areaR06RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLRR 0 hit with left | right
  · exact areaR06RRLLRRL p w left
  · exact areaR06RRLLRRR p w right

theorem areaR06RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLLR 3 hit with left | right
  · exact areaR06RRLLRL p w left
  · exact areaR06RRLLRR p w right

theorem areaR06RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRLL 7 hit with left | right
  · exact areaR06RRLLL p w left
  · exact areaR06RRLLR p w right

def boxR06RRLR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5381801554707744,-4843621399236970),(-13598483966856393,-10878787173485114),(-11993360347120916,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 9, 10]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,0) .done .done)) .done)

theorem geometryR06RRLR : EfficientHigh.check ruleR06RRLR boxR06RRLR = true := by decide +kernel

theorem areaR06RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRLR boxR06RRLR).symm.trans geometryR06RRLR) hit

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRL 5 hit with left | right
  · exact areaR06RRLL p w left
  · exact areaR06RRLR p w right

def boxR06RRR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-4843621399236970,-4305441243766195),(-16318180760227671,-10878787173485114),(-11993360347120916,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06RRRL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-11993360347120916,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06RRRLL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-11993360347120916,-8610882487532389),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def boxR06RRRLLL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-11993360347120916,-8610882487532389),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR06RRRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 6, 7, 1, 9, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRLLL : EfficientHigh.check ruleR06RRRLLL boxR06RRRLLL = true := by decide +kernel

theorem areaR06RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLLL boxR06RRRLLL).symm.trans geometryR06RRRLLL) hit

def boxR06RRRLLR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-11993360347120916,-8610882487532389),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR06RRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 7, 1, 10]⟩,.terminal⟩] (.branch (1,1) .done (.branch (2,1) (.branch (2,3) .done .done) .done))

theorem geometryR06RRRLLR : EfficientHigh.check ruleR06RRRLLR boxR06RRRLLR = true := by decide +kernel

theorem areaR06RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLLR boxR06RRRLLR).symm.trans geometryR06RRRLLR) hit

theorem areaR06RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRLL 3 hit with left | right
  · exact areaR06RRRLLL p w left
  · exact areaR06RRRLLR p w right

def boxR06RRRLR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-11993360347120916,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06RRRLRL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-11993360347120916,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06RRRLRLL : Box := [(57772941641565597,58362461454234633),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-11993360347120916,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RRRLRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RRRLRLL : EfficientHigh.check ruleR06RRRLRLL boxR06RRRLRLL = true := by decide +kernel

theorem areaR06RRRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLRLL boxR06RRRLRLL).symm.trans geometryR06RRRLRLL) hit

def boxR06RRRLRLR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-11993360347120916,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06RRRLRLRL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-11993360347120916,-10302121417326653),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RRRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 6, 7, 1, 9, 10, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR06RRRLRLRL : EfficientHigh.check ruleR06RRRLRLRL boxR06RRRLRLRL = true := by decide +kernel

theorem areaR06RRRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLRLRL boxR06RRRLRLRL).symm.trans geometryR06RRRLRLRL) hit

def boxR06RRRLRLRR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-10302121417326653,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RRRLRLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 6, 7, 1, 9, 8, 10, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR06RRRLRLRR : EfficientHigh.check ruleR06RRRLRLRR boxR06RRRLRLRR = true := by decide +kernel

theorem areaR06RRRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLRLRR boxR06RRRLRLRR).symm.trans geometryR06RRRLRLRR) hit

theorem areaR06RRRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRLRLR 6 hit with left | right
  · exact areaR06RRRLRLRL p w left
  · exact areaR06RRRLRLRR p w right

theorem areaR06RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRLRL 0 hit with left | right
  · exact areaR06RRRLRLL p w left
  · exact areaR06RRRLRLR p w right

def boxR06RRRLRR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-11993360347120916,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06RRRLRRL : Box := [(57772941641565597,58362461454234633),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-11993360347120916,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RRRLRRL : EfficientHigh.check ruleR06RRRLRRL boxR06RRRLRRL = true := by decide +kernel

theorem areaR06RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLRRL boxR06RRRLRRL).symm.trans geometryR06RRRLRRL) hit

def boxR06RRRLRRR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-11993360347120916,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06RRRLRRRL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-11993360347120916,-10302121417326653),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RRRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 7, 1, 9, 10]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06RRRLRRRL : EfficientHigh.check ruleR06RRRLRRRL boxR06RRRLRRRL = true := by decide +kernel

theorem areaR06RRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLRRRL boxR06RRRLRRRL).symm.trans geometryR06RRRLRRRL) hit

def boxR06RRRLRRRR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-16318180760227671,-13598483966856393),(-10302121417326653,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RRRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 9, 8, 10]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRLRRRR : EfficientHigh.check ruleR06RRRLRRRR boxR06RRRLRRRR = true := by decide +kernel

theorem areaR06RRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRLRRRR boxR06RRRLRRRR).symm.trans geometryR06RRRLRRRR) hit

theorem areaR06RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRLRRR 6 hit with left | right
  · exact areaR06RRRLRRRL p w left
  · exact areaR06RRRLRRRR p w right

theorem areaR06RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRLRR 0 hit with left | right
  · exact areaR06RRRLRRL p w left
  · exact areaR06RRRLRRR p w right

theorem areaR06RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRLR 3 hit with left | right
  · exact areaR06RRRLRL p w left
  · exact areaR06RRRLRR p w right

theorem areaR06RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRL 7 hit with left | right
  · exact areaR06RRRLL p w left
  · exact areaR06RRRLR p w right

def boxR06RRRR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-4843621399236970,-4305441243766195),(-13598483966856393,-10878787173485114),(-11993360347120916,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06RRRRL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-4843621399236970,-4305441243766195),(-13598483966856393,-10878787173485114),(-11993360347120916,-8610882487532389),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194)]

def ruleR06RRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 6, 7, 1, 9, 8, 10]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRRL : EfficientHigh.check ruleR06RRRRL boxR06RRRRL = true := by decide +kernel

theorem areaR06RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRL boxR06RRRRL).symm.trans geometryR06RRRRL) hit

def boxR06RRRRR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-4843621399236970,-4305441243766195),(-13598483966856393,-10878787173485114),(-11993360347120916,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06RRRRRL : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-21757574346970227,-19037877553598949),(-4843621399236970,-4305441243766195),(-13598483966856393,-10878787173485114),(-11993360347120916,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 6, 7, 1, 9, 10, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR06RRRRRL : EfficientHigh.check ruleR06RRRRRL boxR06RRRRRL = true := by decide +kernel

theorem areaR06RRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRL boxR06RRRRRL).symm.trans geometryR06RRRRRL) hit

def boxR06RRRRRR : Box := [(57772941641565597,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-13598483966856393,-10878787173485114),(-11993360347120916,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06RRRRRRL : Box := [(57772941641565597,58362461454234633),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-13598483966856393,-10878787173485114),(-11993360347120916,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RRRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RRRRRRL : EfficientHigh.check ruleR06RRRRRRL boxR06RRRRRRL = true := by decide +kernel

theorem areaR06RRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRRL boxR06RRRRRRL).symm.trans geometryR06RRRRRRL) hit

def boxR06RRRRRRR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-13598483966856393,-10878787173485114),(-11993360347120916,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR06RRRRRRRL : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-13598483966856393,-10878787173485114),(-11993360347120916,-10302121417326653),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RRRRRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 6, 7, 1, 9, 10]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRRRRRL : EfficientHigh.check ruleR06RRRRRRRL boxR06RRRRRRRL = true := by decide +kernel

theorem areaR06RRRRRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRRRL boxR06RRRRRRRL).symm.trans geometryR06RRRRRRRL) hit

def boxR06RRRRRRRR : Box := [(58362461454234633,58951981266903670),(367860363105478894,374934600857507334),(222838489188895868,226375608064910089),(-19037877553598949,-16318180760227671),(-4843621399236970,-4305441243766195),(-13598483966856393,-10878787173485114),(-10302121417326653,-8610882487532389),(-8159090380113836,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR06RRRRRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 6, 7, 1, 9, 8, 10]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRRRRRR : EfficientHigh.check ruleR06RRRRRRRR boxR06RRRRRRRR = true := by decide +kernel

theorem areaR06RRRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRRRRR boxR06RRRRRRRR).symm.trans geometryR06RRRRRRRR) hit

theorem areaR06RRRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRRRR 6 hit with left | right
  · exact areaR06RRRRRRRL p w left
  · exact areaR06RRRRRRRR p w right

theorem areaR06RRRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRRR 0 hit with left | right
  · exact areaR06RRRRRRL p w left
  · exact areaR06RRRRRRR p w right

theorem areaR06RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRR 3 hit with left | right
  · exact areaR06RRRRRL p w left
  · exact areaR06RRRRRR p w right

theorem areaR06RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRR 7 hit with left | right
  · exact areaR06RRRRL p w left
  · exact areaR06RRRRR p w right

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRR 5 hit with left | right
  · exact areaR06RRRL p w left
  · exact areaR06RRRR p w right

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 4 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 4 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 0 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (898,2134,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-11356418053261758,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 1, 8, 10]⟩,.terminal⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (898,2134,5,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,58951981266903670),(374934600857507334,382008838609535774),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-6458161865649292,-4305441243766195),(-16318180760227671,-10878787173485114),(-11482315640412944,-8610882487532389),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 7, 1, 9, 8, 10]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (898,2134,9,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4998218805517521),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 9, 8, 10]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (898,2249,8,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(222838489188895868,226375608064910089),(-10878787173485114,-5531289356995066),(-6458161865649292,-4305441243766195),(-16225788513152239,-10878787173485114),(-12871237294709052,-8957596968733103),(-1359848396685640,0),(2152720621883097,4189973272776057)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 1, 9, 10]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (898,2260,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-14401806885061156,-8610882487532389),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨65022047462730240,[0, 2, 1, 9, 10]⟩,.terminal⟩,⟨⟨7035546575197696,[0, 6, 1, 10]⟩,.terminal⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (898,2260,7,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(382008838609535774,396157314113592655),(222838489188895868,226375608064910089),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-14402028822450793,-8610882487532389),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 9, 8, 10]⟩,.terminal⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (898,2260,10,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6450377483765374,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1957533893456919),(-10878787173485114,-5439393586742557),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6450377483765374,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1957533893456919),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR13LL : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6450377483765374,-5377909363765785),(-21757574346970227,-10878787173485114),(-8610882487532389,-1957533893456919),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨60868816228890624,[1, 9, 10, 11, 0, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11188777809037312,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit

def boxR13LR : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-5377909363765785,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1957533893456919),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR13LRL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-5377909363765785,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1957533893456919),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR13LRLL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5377909363765785,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1957533893456919),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR13LRLLL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(222838489188895868,224607048626902978),(-21757574346970227,-16318180760227671),(-5377909363765785,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1957533893456919),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR13LRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR13LRLLL : EfficientHigh.check ruleR13LRLLL boxR13LRLLL = true := by decide +kernel

theorem areaR13LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLLL boxR13LRLLL).symm.trans geometryR13LRLLL) hit

def boxR13LRLLR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(224607048626902978,226375608064910089),(-21757574346970227,-16318180760227671),(-5377909363765785,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1957533893456919),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR13LRLLR : FullHigh.Rule := .corner [⟨⟨60868816228890624,[1, 9, 10, 11, 0, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11188777809037312,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR13LRLLR : EfficientHigh.check ruleR13LRLLR boxR13LRLLR = true := by decide +kernel

theorem areaR13LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLLR boxR13LRLLR).symm.trans geometryR13LRLLR) hit

theorem areaR13LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRLL 2 hit with left | right
  · exact areaR13LRLLL p w left
  · exact areaR13LRLLR p w right

def boxR13LRLR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-5377909363765785,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1957533893456919),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR13LRLRL : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(222838489188895868,224607048626902978),(-16318180760227671,-10878787173485114),(-5377909363765785,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1957533893456919),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR13LRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR13LRLRL : EfficientHigh.check ruleR13LRLRL boxR13LRLRL = true := by decide +kernel

theorem areaR13LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLRL boxR13LRLRL).symm.trans geometryR13LRLRL) hit

def boxR13LRLRR : Box := [(66026219018932111,70742377520284405),(353711887601422013,367860363105478894),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(-5377909363765785,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1957533893456919),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR13LRLRR : FullHigh.Rule := .corner [⟨⟨60868816228890624,[1, 9, 10, 11, 0, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11188777809037312,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR13LRLRR : EfficientHigh.check ruleR13LRLRR boxR13LRLRR = true := by decide +kernel

theorem areaR13LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRLRR boxR13LRLRR).symm.trans geometryR13LRLRR) hit

theorem areaR13LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRLR 2 hit with left | right
  · exact areaR13LRLRL p w left
  · exact areaR13LRLRR p w right

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LRL 3 hit with left | right
  · exact areaR13LRLL p w left
  · exact areaR13LRLR p w right

def boxR13LRR : Box := [(70742377520284405,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-5377909363765785,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1957533893456919),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR13LRR : FullHigh.Rule := .corner [⟨⟨60868816228890624,[1, 9, 10, 11, 0, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11188777809037312,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR13LRR : EfficientHigh.check ruleR13LRR boxR13LRR = true := by decide +kernel

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LRR boxR13LRR).symm.trans geometryR13LRR) hit

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 0 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 4 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,75458536021636699),(353711887601422013,367860363105478894),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6450377483765374,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,-1957533893456919),(-10878787173485114,-5439393586742557),(3229080932824645,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨60868816228890624,[1, 9, 10, 11, 0, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11188777809037312,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (898,2261,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def boxR14LL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨60868816228890624,[1, 9, 10, 11, 0, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11188777809037312,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit

def boxR14LR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def boxR14LRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR14LRLL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR14LRLLL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-5381801554707744,-4843621399236970),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR14LRLLL : FullHigh.Rule := .corner [⟨⟨60868816228890624,[1, 9, 10, 11, 0, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11188777809037312,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR14LRLLL : EfficientHigh.check ruleR14LRLLL boxR14LRLLL = true := by decide +kernel

theorem areaR14LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLLL boxR14LRLLL).symm.trans geometryR14LRLLL) hit

def boxR14LRLLR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-4843621399236970,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR14LRLLRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-4843621399236970,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR14LRLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 2, 7, 1, 8, 10]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,0) .done .done)

theorem geometryR14LRLLRL : EfficientHigh.check ruleR14LRLLRL boxR14LRLLRL = true := by decide +kernel

theorem areaR14LRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLLRL boxR14LRLLRL).symm.trans geometryR14LRLLRL) hit

def boxR14LRLLRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-16318180760227671),(-4843621399236970,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR14LRLLRR : FullHigh.Rule := .corner [⟨⟨60868816228890624,[1, 9, 10, 11, 0, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11188777809037312,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR14LRLLRR : EfficientHigh.check ruleR14LRLLRR boxR14LRLLRR = true := by decide +kernel

theorem areaR14LRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLLRR boxR14LRLLRR).symm.trans geometryR14LRLLRR) hit

theorem areaR14LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLLR 0 hit with left | right
  · exact areaR14LRLLRL p w left
  · exact areaR14LRLLRR p w right

theorem areaR14LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLL 4 hit with left | right
  · exact areaR14LRLLL p w left
  · exact areaR14LRLLR p w right

def boxR14LRLR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR14LRLRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-5381801554707744,-4843621399236970),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR14LRLRL : FullHigh.Rule := .corner [⟨⟨60868816228890624,[1, 9, 10, 11, 0, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11188777809037312,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR14LRLRL : EfficientHigh.check ruleR14LRLRL boxR14LRLRL = true := by decide +kernel

theorem areaR14LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRL boxR14LRLRL).symm.trans geometryR14LRLRL) hit

def boxR14LRLRR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-4843621399236970,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR14LRLRRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-4843621399236970,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR14LRLRRLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,224607048626902978),(-16318180760227671,-10878787173485114),(-4843621399236970,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR14LRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR14LRLRRLL : EfficientHigh.check ruleR14LRLRRLL boxR14LRLRRLL = true := by decide +kernel

theorem areaR14LRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRRLL boxR14LRLRRLL).symm.trans geometryR14LRLRRLL) hit

def boxR14LRLRRLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(224607048626902978,226375608064910089),(-16318180760227671,-10878787173485114),(-4843621399236970,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR14LRLRRLR : FullHigh.Rule := .corner [⟨⟨60868816228890624,[1, 9, 10, 11, 0, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11188777809037312,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR14LRLRRLR : EfficientHigh.check ruleR14LRLRRLR boxR14LRLRRLR = true := by decide +kernel

theorem areaR14LRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRRLR boxR14LRLRRLR).symm.trans geometryR14LRLRRLR) hit

theorem areaR14LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLRRL 2 hit with left | right
  · exact areaR14LRLRRLL p w left
  · exact areaR14LRLRRLR p w right

def boxR14LRLRRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-16318180760227671,-10878787173485114),(-4843621399236970,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR14LRLRRR : FullHigh.Rule := .corner [⟨⟨60868816228890624,[1, 9, 10, 11, 0, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11188777809037312,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR14LRLRRR : EfficientHigh.check ruleR14LRLRRR boxR14LRLRRR = true := by decide +kernel

theorem areaR14LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRLRRR boxR14LRLRRR).symm.trans geometryR14LRLRRR) hit

theorem areaR14LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLRR 0 hit with left | right
  · exact areaR14LRLRRL p w left
  · exact areaR14LRLRRR p w right

theorem areaR14LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRLR 4 hit with left | right
  · exact areaR14LRLRL p w left
  · exact areaR14LRLRR p w right

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LRL 3 hit with left | right
  · exact areaR14LRLL p w left
  · exact areaR14LRLR p w right

def boxR14LRR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-5381801554707744,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨60868816228890624,[1, 9, 10, 11, 0, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11188777809037312,[11, 0, 2, 1, 10]⟩,.terminal⟩] (.branch (2,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 7 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 4 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-21757574346970227,-10878787173485114),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-10878787173485114,0),(3229080932824645,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨60868816228890624,[1, 9, 10, 11, 0, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11188777809037312,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (898,2261,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def boxR15LL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-5381801554707744),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨60868816228890624,[1, 9, 10, 11, 0, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11188777809037312,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit

def boxR15LR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(2152720621883097,3229080932824645)]

def boxR15LRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR15LRLL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-21757574346970227,-16318180760227671),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR15LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 6, 2, 1, 10]⟩,.terminal⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR15LRLL : EfficientHigh.check ruleR15LRLL boxR15LRLL = true := by decide +kernel

theorem areaR15LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLL boxR15LRLL).symm.trans geometryR15LRLL) hit

def boxR15LRLR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR15LRLRL : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-5381801554707744,-4843621399236970),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR15LRLRL : FullHigh.Rule := .corner [⟨⟨60868816228890624,[1, 9, 10, 11, 0, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11188777809037312,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR15LRLRL : EfficientHigh.check ruleR15LRLRL boxR15LRLRL = true := by decide +kernel

theorem areaR15LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLRL boxR15LRLRL).symm.trans geometryR15LRLRL) hit

def boxR15LRLRR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-4843621399236970,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR15LRLRRL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-4843621399236970,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def boxR15LRLRRLL : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(222838489188895868,224607048626902978),(-10878787173485114,-5439393586742557),(-4843621399236970,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR15LRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR15LRLRRLL : EfficientHigh.check ruleR15LRLRRLL boxR15LRLRRLL = true := by decide +kernel

theorem areaR15LRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLRRLL boxR15LRLRRLL).symm.trans geometryR15LRLRRLL) hit

def boxR15LRLRRLR : Box := [(66026219018932111,70742377520284405),(339563412097365133,353711887601422013),(224607048626902978,226375608064910089),(-10878787173485114,-5439393586742557),(-4843621399236970,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR15LRLRRLR : FullHigh.Rule := .corner [⟨⟨60868816228890624,[1, 9, 10, 11, 0, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11188777809037312,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR15LRLRRLR : EfficientHigh.check ruleR15LRLRRLR boxR15LRLRRLR = true := by decide +kernel

theorem areaR15LRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLRRLR boxR15LRLRRLR).symm.trans geometryR15LRLRRLR) hit

theorem areaR15LRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLRRL 2 hit with left | right
  · exact areaR15LRLRRLL p w left
  · exact areaR15LRLRRLR p w right

def boxR15LRLRRR : Box := [(70742377520284405,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-4843621399236970,-4305441243766195),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-10878787173485114,-5439393586742557),(2152720621883097,3229080932824645)]

def ruleR15LRLRRR : FullHigh.Rule := .corner [⟨⟨60868816228890624,[1, 9, 10, 11, 0, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11188777809037312,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR15LRLRRR : EfficientHigh.check ruleR15LRLRRR boxR15LRLRRR = true := by decide +kernel

theorem areaR15LRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRLRRR boxR15LRLRRR).symm.trans geometryR15LRLRRR) hit

theorem areaR15LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLRR 0 hit with left | right
  · exact areaR15LRLRRL p w left
  · exact areaR15LRLRRR p w right

theorem areaR15LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRLR 4 hit with left | right
  · exact areaR15LRLRL p w left
  · exact areaR15LRLRR p w right

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LRL 5 hit with left | right
  · exact areaR15LRLL p w left
  · exact areaR15LRLR p w right

def boxR15LRR : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-5381801554707744,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(2152720621883097,3229080932824645)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨60868816228890624,[1, 9, 10, 11, 0, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11188777809037312,[11, 0, 2, 1, 10]⟩,.terminal⟩] (.branch (2,1) (.branch (0,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 7 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(66026219018932111,75458536021636699),(339563412097365133,353711887601422013),(222838489188895868,226375608064910089),(-10878787173485114,-5439393586742557),(-6458161865649292,-4305441243766195),(-21757574346970227,-10878787173485114),(-8610882487532389,0),(-10878787173485114,0),(3229080932824645,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨60868816228890624,[1, 9, 10, 11, 0, 2]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11188777809037312,[11, 0, 2, 1, 10]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : stationaryView.lookup (898,2261,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0898B002
