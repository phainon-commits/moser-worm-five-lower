import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0414B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(2358079250676146,4716158501352293),(127336279536511924,134410517288540364),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(1614540466412322,2152720621883097),(-20806024994661773,-16318180760227671),(1630167596831328,4305441243766194),(0,2719696793371278),(6237211665050792,8610882487532388)]

def boxR00L : Box := [(2358079250676146,3537118876014219),(127336279536511924,134410517288540364),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(1614540466412322,2152720621883097),(-20806024994661773,-16318180760227671),(1630167596831328,4305441243766194),(0,2719696793371278),(6237211665050792,8610882487532388)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 3, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(3537118876014219,4716158501352293),(127336279536511924,134410517288540364),(205152894808824767,212227132560853208),(-24477271140341506,-21757574346970227),(1614540466412322,2152720621883097),(-20806024994661773,-16318180760227671),(1630167596831328,4305441243766194),(0,2719696793371278),(6237211665050792,8610882487532388)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨62111949937331968,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨8009479472015360,[2, 12, 1, 4, 7]⟩,.terminal⟩,⟨⟨1936164628580608,[2, 8, 12, 1, 4]⟩,.terminal⟩] (.branch (2,1) .done (.branch (2,3) .done .done))

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 0 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (414,84,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,4716158501352293),(134410517288540364,141484755040568805),(198078657056796327,212227132560853208),(-24477271140341506,-21757574346970227),(0,2152720621883097),(-21757574346970227,-16318180760227671),(733148549387017,4305441243766194),(0,2719696793371278),(5267266729560396,8610882487532388)]

def ruleR01 : FullHigh.Rule := .corner [⟨⟨27990234965870336,[2, 3, 1, 4, 0]⟩,.terminal⟩,⟨⟨34325491120242176,[2, 12, 1, 4, 7]⟩,.terminal⟩,⟨⟨9741867951815424,[2, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01 : EfficientHigh.check ruleR01 boxR01 = true := by decide +kernel

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01 boxR01).symm.trans geometryR01) hit

theorem source_R01 : stationaryView.lookup (414,84,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(225933468205408311,226375608064910089),(-8159090380113836,-6799241983428197),(6458161865649291,8491168162525597),(-6799241983428197,-5439393586742557),(6695415096898870,8610882487532388),(0,1359848396685639),(1883630544147709,2152720621883097)]

def ruleR02 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 12, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02 : EfficientHigh.check ruleR02 boxR02 = true := by decide +kernel

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02 boxR02).symm.trans geometryR02) hit

theorem source_R02 : stationaryView.lookup (414,297,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(2172493225687104,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR03L : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(2172493225687104,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR03LL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(2172493225687104,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,11839963420357033)]

def boxR03LLL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(2172493225687104,5391687856609746),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,11839963420357033)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit

def boxR03LLR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(5391687856609746,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,11839963420357033)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨15785677492588288,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨48352219625122048,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨7919696920217600,[1, 9, 4, 7, 0, 2]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 4 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(2172493225687104,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,5439393586742556),(11839963420357033,12916323731298582)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(2172493225687104,8610882487532388),(-21757574346970227,-16318180760227671),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,12916323731298582)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (414,963,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(1770058048168740,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR04L : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(1770058048168740,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR04LL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(1770058048168740,5190470267850564),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,12916323731298582)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit

def boxR04LR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(5190470267850564,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR04LRL : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(5190470267850564,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,11839963420357033)]

def boxR04LRLL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(5190470267850564,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,11839963420357033)]

def boxR04LRLLL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(212227132560853208,213995691998860318),(-21757574346970227,-16318180760227671),(5190470267850564,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,11839963420357033)]

def boxR04LRLLLL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(212227132560853208,213995691998860318),(-21757574346970227,-16318180760227671),(5190470267850564,6900676377691476),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,11839963420357033)]

def ruleR04LRLLLL : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04LRLLLL : EfficientHigh.check ruleR04LRLLLL boxR04LRLLLL = true := by decide +kernel

theorem areaR04LRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRLLLL boxR04LRLLLL).symm.trans geometryR04LRLLLL) hit

def boxR04LRLLLR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(212227132560853208,213995691998860318),(-21757574346970227,-16318180760227671),(6900676377691476,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,11839963420357033)]

def boxR04LRLLLRL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(212227132560853208,213995691998860318),(-21757574346970227,-16318180760227671),(6900676377691476,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,11301783264886259)]

def boxR04LRLLLRLL : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(212227132560853208,213995691998860318),(-21757574346970227,-16318180760227671),(6900676377691476,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,11301783264886259)]

def ruleR04LRLLLRLL : FullHigh.Rule := .corner [⟨⟨15200649725516032,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨50884827566211840,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨5972116746200064,[9, 4, 7, 0, 2, 12, 1]⟩,.terminal⟩] .done

theorem geometryR04LRLLLRLL : EfficientHigh.check ruleR04LRLLLRLL boxR04LRLLLRLL = true := by decide +kernel

theorem areaR04LRLLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRLLLRLL boxR04LRLLLRLL).symm.trans geometryR04LRLLLRLL) hit

def boxR04LRLLLRLR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(212227132560853208,213995691998860318),(-21757574346970227,-16318180760227671),(6900676377691476,8610882487532388),(-13598483966856393,-10878787173485114),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,11301783264886259)]

def ruleR04LRLLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 9, 6, 4, 7, 11, 0]⟩,(.cut 1 6 true (.side 1 true) (.cut 2 5 true (.side 6 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) (.branch (0,3) (.branch (0,1) .done (.branch (1,3) .done .done)) .done) .done)

theorem geometryR04LRLLLRLR : EfficientHigh.check ruleR04LRLLLRLR boxR04LRLLLRLR = true := by decide +kernel

theorem areaR04LRLLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRLLLRLR boxR04LRLLLRLR).symm.trans geometryR04LRLLLRLR) hit

theorem areaR04LRLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LRLLLRL 5 hit with left | right
  · exact areaR04LRLLLRLL p w left
  · exact areaR04LRLLLRLR p w right

def boxR04LRLLLRR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(212227132560853208,213995691998860318),(-21757574346970227,-16318180760227671),(6900676377691476,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,5439393586742556),(11301783264886259,11839963420357033)]

def ruleR04LRLLLRR : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04LRLLLRR : EfficientHigh.check ruleR04LRLLLRR boxR04LRLLLRR = true := by decide +kernel

theorem areaR04LRLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRLLLRR boxR04LRLLLRR).symm.trans geometryR04LRLLLRR) hit

theorem areaR04LRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LRLLLR 8 hit with left | right
  · exact areaR04LRLLLRL p w left
  · exact areaR04LRLLLRR p w right

theorem areaR04LRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LRLLL 4 hit with left | right
  · exact areaR04LRLLLL p w left
  · exact areaR04LRLLLR p w right

def boxR04LRLLR : Box := [(0,9432317002704587),(127336279536511924,134410517288540364),(213995691998860318,215764251436867428),(-21757574346970227,-16318180760227671),(5190470267850564,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,11839963420357033)]

def ruleR04LRLLR : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04LRLLR : EfficientHigh.check ruleR04LRLLR boxR04LRLLR = true := by decide +kernel

theorem areaR04LRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRLLR boxR04LRLLR).symm.trans geometryR04LRLLR) hit

theorem areaR04LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LRLL 2 hit with left | right
  · exact areaR04LRLLL p w left
  · exact areaR04LRLLR p w right

def boxR04LRLR : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(5190470267850564,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,11839963420357033)]

def ruleR04LRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 9, 6, 4, 7, 0]⟩,(.cut 2 6 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04LRLR : EfficientHigh.check ruleR04LRLR boxR04LRLR = true := by decide +kernel

theorem areaR04LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRLR boxR04LRLR).symm.trans geometryR04LRLR) hit

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LRL 1 hit with left | right
  · exact areaR04LRLL p w left
  · exact areaR04LRLR p w right

def boxR04LRR : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(5190470267850564,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,5439393586742556),(11839963420357033,12916323731298582)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 8 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 4 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(0,9432317002704587),(127336279536511924,141484755040568805),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(1770058048168740,8610882487532388),(-16318180760227671,-10878787173485114),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,12916323731298582)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (414,963,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,219301370312881648),(-21757574346970227,-16318180760227671),(1787790701485534,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR05L : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(1787790701485534,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR05LL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(1787790701485534,5199336594508961),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,12916323731298582)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit

def boxR05LR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(5199336594508961,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,12916323731298582)]

def boxR05LRL : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(5199336594508961,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,11839963420357033)]

def boxR05LRLL : Box := [(0,9432317002704587),(113187804032455044,120262041784483484),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(5199336594508961,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,11839963420357033)]

def ruleR05LRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 5, 1, 9, 6, 4, 11, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05LRLL : EfficientHigh.check ruleR05LRLL boxR05LRLL = true := by decide +kernel

theorem areaR05LRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLL boxR05LRLL).symm.trans geometryR05LRLL) hit

def boxR05LRLR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(5199336594508961,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,11839963420357033)]

def boxR05LRLRL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(212227132560853208,213995691998860318),(-21757574346970227,-16318180760227671),(5199336594508961,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,11839963420357033)]

def boxR05LRLRLL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(212227132560853208,213995691998860318),(-21757574346970227,-16318180760227671),(5199336594508961,6905109541020674),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,11839963420357033)]

def ruleR05LRLRLL : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05LRLRLL : EfficientHigh.check ruleR05LRLRLL boxR05LRLRLL = true := by decide +kernel

theorem areaR05LRLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRLL boxR05LRLRLL).symm.trans geometryR05LRLRLL) hit

def boxR05LRLRLR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(212227132560853208,213995691998860318),(-21757574346970227,-16318180760227671),(6905109541020674,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,11839963420357033)]

def boxR05LRLRLRL : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(212227132560853208,213995691998860318),(-21757574346970227,-16318180760227671),(6905109541020674,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,11301783264886259)]

def ruleR05LRLRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 12, 1, 9, 6, 4, 11, 0]⟩,(.cut 1 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR05LRLRLRL : EfficientHigh.check ruleR05LRLRLRL boxR05LRLRLRL = true := by decide +kernel

theorem areaR05LRLRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRLRL boxR05LRLRLRL).symm.trans geometryR05LRLRLRL) hit

def boxR05LRLRLRR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(212227132560853208,213995691998860318),(-21757574346970227,-16318180760227671),(6905109541020674,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(11301783264886259,11839963420357033)]

def ruleR05LRLRLRR : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05LRLRLRR : EfficientHigh.check ruleR05LRLRLRR boxR05LRLRLRR = true := by decide +kernel

theorem areaR05LRLRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRLRR boxR05LRLRLRR).symm.trans geometryR05LRLRLRR) hit

theorem areaR05LRLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLRLR 8 hit with left | right
  · exact areaR05LRLRLRL p w left
  · exact areaR05LRLRLRR p w right

theorem areaR05LRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLRL 4 hit with left | right
  · exact areaR05LRLRLL p w left
  · exact areaR05LRLRLR p w right

def boxR05LRLRR : Box := [(0,9432317002704587),(120262041784483484,127336279536511924),(213995691998860318,215764251436867428),(-21757574346970227,-16318180760227671),(5199336594508961,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,11839963420357033)]

def ruleR05LRLRR : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05LRLRR : EfficientHigh.check ruleR05LRLRR boxR05LRLRR = true := by decide +kernel

theorem areaR05LRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRLRR boxR05LRLRR).symm.trans geometryR05LRLRR) hit

theorem areaR05LRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRLR 2 hit with left | right
  · exact areaR05LRLRL p w left
  · exact areaR05LRLRR p w right

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LRL 1 hit with left | right
  · exact areaR05LRLL p w left
  · exact areaR05LRLR p w right

def boxR05LRR : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(212227132560853208,215764251436867428),(-21757574346970227,-16318180760227671),(5199336594508961,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(11839963420357033,12916323731298582)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 8 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 4 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(0,9432317002704587),(113187804032455044,127336279536511924),(215764251436867428,219301370312881648),(-21757574346970227,-16318180760227671),(1787790701485534,8610882487532388),(-10878787173485114,-5439393586742557),(8610882487532388,12916323731298582),(0,5439393586742556),(10763603109415485,12916323731298582)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨8011601433632256,[9, 4, 11, 0, 2, 1]⟩,.terminal⟩,⟨⟨7031764667311360,[2, 1, 9, 4]⟩,.terminal⟩,⟨⟨24323978310355712,[2, 1, 9, 4, 11]⟩,.terminal⟩,⟨⟨32690249626628608,[9, 4, 11, 0, 2, 3, 1]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (414,963,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,2358079250676146),(116724922908469264,120262041784483484),(212227132560853208,219301370312881648),(-16318180760227671,-13598483966856393),(9687242798473936,10763603109415485),(-19400927851656032,-16318180760227671),(12916323731298582,13992684042240130),(0,3921856332848153),(8610882487532388,10864925454120038)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 12, 1, 9, 4, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (414,1664,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,18864634005409174),(113187804032455044,120262041784483484),(198078657056796327,212227132560853208),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,13992684042240130),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR07L : Box := [(0,18864634005409174),(113187804032455044,116724922908469264),(198078657056796327,212227132560853208),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,13992684042240130),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR07LL : Box := [(0,18864634005409174),(113187804032455044,116724922908469264),(198078657056796327,212227132560853208),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-16318180760227671,-10878787173485114),(12916323731298582,13992684042240130),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨60975640309364224,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨4609592570352640,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨4299205841090048,[0, 1, 9, 6, 4]⟩,.terminal⟩,⟨⟨2173155317121024,[0, 12, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit

def boxR07LR : Box := [(0,18864634005409174),(113187804032455044,116724922908469264),(198078657056796327,212227132560853208),(-21757574346970227,-16318180760227671),(13992684042240130,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,13992684042240130),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨66613763932144640,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨5443830105783296,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 4 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(0,18864634005409174),(116724922908469264,120262041784483484),(198078657056796327,212227132560853208),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-16318180760227671,-10878787173485114),(12916323731298582,13992684042240130),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨66613763932144640,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨5443830105783296,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 1 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (414,1676,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,18864634005409174),(113187804032455044,120262041784483484),(198078657056796327,212227132560853208),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR08L : Box := [(0,18864634005409174),(113187804032455044,116724922908469264),(198078657056796327,212227132560853208),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR08LL : Box := [(0,18864634005409174),(113187804032455044,116724922908469264),(198078657056796327,212227132560853208),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR08LLL : Box := [(0,18864634005409174),(113187804032455044,114956363470462154),(198078657056796327,212227132560853208),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(0,10878787173485113),(8610882487532388,17221764975064777)]

def boxR08LLLL : Box := [(0,18864634005409174),(113187804032455044,114956363470462154),(198078657056796327,212227132560853208),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR08LLLLL : Box := [(0,9432317002704587),(113187804032455044,114956363470462154),(198078657056796327,212227132560853208),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,17221764975064777)]

def ruleR08LLLLL : FullHigh.Rule := .corner [⟨⟨66613763932144640,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨5443830105783296,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LLLLL : EfficientHigh.check ruleR08LLLLL boxR08LLLLL = true := by decide +kernel

theorem areaR08LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLLL boxR08LLLLL).symm.trans geometryR08LLLLL) hit

def boxR08LLLLR : Box := [(9432317002704587,18864634005409174),(113187804032455044,114956363470462154),(198078657056796327,212227132560853208),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR08LLLLRL : Box := [(9432317002704587,18864634005409174),(113187804032455044,114956363470462154),(198078657056796327,212227132560853208),(-21757574346970227,-19037877553598949),(12916323731298582,13992684042240130),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,17221764975064777)]

def boxR08LLLLRLL : Box := [(9432317002704587,14148475504056880),(113187804032455044,114956363470462154),(198078657056796327,212227132560853208),(-21757574346970227,-19037877553598949),(12916323731298582,13992684042240130),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,17221764975064777)]

def ruleR08LLLLRLL : FullHigh.Rule := .corner [⟨⟨66613763932144640,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨5443830105783296,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LLLLRLL : EfficientHigh.check ruleR08LLLLRLL boxR08LLLLRLL = true := by decide +kernel

theorem areaR08LLLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLLRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLLRLL boxR08LLLLRLL).symm.trans geometryR08LLLLRLL) hit

def boxR08LLLLRLR : Box := [(14148475504056880,18864634005409174),(113187804032455044,114956363470462154),(198078657056796327,212227132560853208),(-21757574346970227,-19037877553598949),(12916323731298582,13992684042240130),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,17221764975064777)]

def ruleR08LLLLRLR : FullHigh.Rule := .corner [⟨⟨58779773509936640,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨13277820527991296,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LLLLRLR : EfficientHigh.check ruleR08LLLLRLR boxR08LLLLRLR = true := by decide +kernel

theorem areaR08LLLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLLRLR boxR08LLLLRLR).symm.trans geometryR08LLLLRLR) hit

theorem areaR08LLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLLLRL 0 hit with left | right
  · exact areaR08LLLLRLL p w left
  · exact areaR08LLLLRLR p w right

def boxR08LLLLRR : Box := [(9432317002704587,18864634005409174),(113187804032455044,114956363470462154),(198078657056796327,212227132560853208),(-19037877553598949,-16318180760227671),(12916323731298582,13992684042240130),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(0,5439393586742556),(8610882487532388,17221764975064777)]

def ruleR08LLLLRR : FullHigh.Rule := .corner [⟨⟨66613763932144640,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨5443830105783296,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LLLLRR : EfficientHigh.check ruleR08LLLLRR boxR08LLLLRR = true := by decide +kernel

theorem areaR08LLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLLRR boxR08LLLLRR).symm.trans geometryR08LLLLRR) hit

theorem areaR08LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLLLR 3 hit with left | right
  · exact areaR08LLLLRL p w left
  · exact areaR08LLLLRR p w right

theorem areaR08LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLLL 0 hit with left | right
  · exact areaR08LLLLL p w left
  · exact areaR08LLLLR p w right

def boxR08LLLR : Box := [(0,18864634005409174),(113187804032455044,114956363470462154),(198078657056796327,212227132560853208),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(5439393586742556,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR08LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 12, 1, 9, 4]⟩,.terminal⟩] .done

theorem geometryR08LLLR : EfficientHigh.check ruleR08LLLR boxR08LLLR = true := by decide +kernel

theorem areaR08LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLLR boxR08LLLR).symm.trans geometryR08LLLR) hit

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLL 7 hit with left | right
  · exact areaR08LLLL p w left
  · exact areaR08LLLR p w right

def boxR08LLR : Box := [(0,18864634005409174),(114956363470462154,116724922908469264),(198078657056796327,212227132560853208),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨66613763932144640,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨5443830105783296,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(0,18864634005409174),(113187804032455044,116724922908469264),(198078657056796327,212227132560853208),(-21757574346970227,-16318180760227671),(13992684042240130,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨66613763932144640,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨5443830105783296,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 4 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(0,18864634005409174),(116724922908469264,120262041784483484),(198078657056796327,212227132560853208),(-21757574346970227,-16318180760227671),(12916323731298582,15069044353181679),(-21757574346970227,-16318180760227671),(12916323731298582,13992684042240130),(0,10878787173485113),(8610882487532388,17221764975064777)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨66613763932144640,[0, 1, 6, 4, 7]⟩,.terminal⟩,⟨⟨5443830105783296,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 1 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (414,1676,1,0) = some boxR08 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0414B000
