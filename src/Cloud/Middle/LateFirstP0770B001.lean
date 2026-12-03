import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0770B001
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,1768559438007110),(-21757574346970227,-19037877553598949),(-8298066060294936,-4313074304702631),(-13598483966856393,-10878787173485114),(-7271808115063899,-4305441243766195),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR00 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 12, 4]⟩,.terminal⟩] .done

theorem geometryR00 : EfficientHigh.check ruleR00 boxR00 = true := by decide +kernel

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00 boxR00).symm.trans geometryR00) hit

theorem source_R00 : stationaryView.lookup (770,1737,16,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(339563412097365133,346637649849393573),(0,1768559438007110),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-13598483966856393,-10878787173485114),(-8558520395672848,-4305441243766195),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR01L : Box := [(56593902016227524,57772941641565597),(339563412097365133,346637649849393573),(0,1768559438007110),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-13598483966856393,-10878787173485114),(-8558520395672848,-4305441243766195),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,1768559438007110),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-13598483966856393,-10878787173485114),(-8558520395672848,-4305441243766195),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR01RL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,1768559438007110),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-13598483966856393,-10878787173485114),(-8558520395672848,-4305441243766195),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 12]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,1768559438007110),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-13598483966856393,-10878787173485114),(-8558520395672848,-4305441243766195),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR01RRL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,1768559438007110),(-19037877553598949,-16318180760227671),(-6458161865649292,-5381801554707744),(-13598483966856393,-10878787173485114),(-8558520395672848,-4305441243766195),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit

def boxR01RRR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,1768559438007110),(-19037877553598949,-16318180760227671),(-5381801554707744,-4305441243766195),(-13598483966856393,-10878787173485114),(-8558520395672848,-4305441243766195),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def boxR01RRRL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,1768559438007110),(-19037877553598949,-16318180760227671),(-5381801554707744,-4305441243766195),(-13598483966856393,-10878787173485114),(-8558520395672848,-6431980819719522),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR01RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01RRRL : EfficientHigh.check ruleR01RRRL boxR01RRRL = true := by decide +kernel

theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRL boxR01RRRL).symm.trans geometryR01RRRL) hit

def boxR01RRRR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,1768559438007110),(-19037877553598949,-16318180760227671),(-5381801554707744,-4305441243766195),(-13598483966856393,-10878787173485114),(-6431980819719522,-4305441243766195),(-2719696793371279,0),(1076360310941548,2152720621883097)]

def ruleR01RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,.terminal⟩] .done

theorem geometryR01RRRR : EfficientHigh.check ruleR01RRRR boxR01RRRR = true := by decide +kernel

theorem areaR01RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRR boxR01RRRR).symm.trans geometryR01RRRR) hit

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRR 6 hit with left | right
  · exact areaR01RRRL p w left
  · exact areaR01RRRR p w right

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 4 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 4 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (770,1737,17,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,-720551440797306),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

def boxR02L : Box := [(56593902016227524,57772941641565597),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,-720551440797306),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,-720551440797306),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

def boxR02RL : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-4305441243766195,-2512996342281751),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(57772941641565597,58951981266903670),(346637649849393573,353711887601422013),(3537118876014220,5305678314021330),(-21757574346970227,-16318180760227671),(-2512996342281751,-720551440797306),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(0,1076360310941548)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 4 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (770,1763,7,0) = some boxR02 := by native_decide

def boxR03 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR03L : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR03RL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR03RLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR03RLLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03RLLL : EfficientHigh.check ruleR03RLLL boxR03RLLL = true := by decide +kernel

theorem areaR03RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLLL boxR03RLLL).symm.trans geometryR03RLLL) hit

def boxR03RLLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR03RLLRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR03RLLRLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-4843621399236970,-4305441243766195),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR03RLLRLLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-4843621399236970,-4305441243766195),(-10878787173485114,-9518938776799475),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR03RLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR03RLLRLLL : EfficientHigh.check ruleR03RLLRLLL boxR03RLLRLLL = true := by decide +kernel

theorem areaR03RLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLLRLLL boxR03RLLRLLL).symm.trans geometryR03RLLRLLL) hit

def boxR03RLLRLLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-4843621399236970,-4305441243766195),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR03RLLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03RLLRLLR : EfficientHigh.check ruleR03RLLRLLR boxR03RLLRLLR = true := by decide +kernel

theorem areaR03RLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLLRLLR boxR03RLLRLLR).symm.trans geometryR03RLLRLLR) hit

theorem areaR03RLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLLRLL 6 hit with left | right
  · exact areaR03RLLRLLL p w left
  · exact areaR03RLLRLLR p w right

def boxR03RLLRLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-4843621399236970,-4305441243766195),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR03RLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR03RLLRLR : EfficientHigh.check ruleR03RLLRLR boxR03RLLRLR = true := by decide +kernel

theorem areaR03RLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLLRLR boxR03RLLRLR).symm.trans geometryR03RLLRLR) hit

theorem areaR03RLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLLRL 5 hit with left | right
  · exact areaR03RLLRLL p w left
  · exact areaR03RLLRLR p w right

def boxR03RLLRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]

def ruleR03RLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR03RLLRR : EfficientHigh.check ruleR03RLLRR boxR03RLLRR = true := by decide +kernel

theorem areaR03RLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLLRR boxR03RLLRR).symm.trans geometryR03RLLRR) hit

theorem areaR03RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLLR 7 hit with left | right
  · exact areaR03RLLRL p w left
  · exact areaR03RLLRR p w right

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RLL 3 hit with left | right
  · exact areaR03RLLL p w left
  · exact areaR03RLLR p w right

def boxR03RLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03RLR : EfficientHigh.check ruleR03RLR boxR03RLR = true := by decide +kernel

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLR boxR03RLR).symm.trans geometryR03RLR) hit

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 2 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-4843621399236970,-4305441243766195),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 0 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (770,2011,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-5381801554707744,-4843621399236970),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR04L : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-5381801554707744,-4843621399236970),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-5381801554707744,-4843621399236970),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR04RL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-5381801554707744,-5112711476972357),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR04RLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-5381801554707744,-5112711476972357),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR04RLLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-5381801554707744,-5112711476972357),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (2,1) (.branch (0,0) .done (.branch (2,3) (.branch (1,3) (.branch (2,0) .done .done) .done) .done)) .done) .done)

theorem geometryR04RLLL : EfficientHigh.check ruleR04RLLL boxR04RLLL = true := by decide +kernel

theorem areaR04RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLLL boxR04RLLL).symm.trans geometryR04RLLL) hit

def boxR04RLLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-5381801554707744,-5112711476972357),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RLLR : EfficientHigh.check ruleR04RLLR boxR04RLLR = true := by decide +kernel

theorem areaR04RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLLR boxR04RLLR).symm.trans geometryR04RLLR) hit

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RLL 2 hit with left | right
  · exact areaR04RLLL p w left
  · exact areaR04RLLR p w right

def boxR04RLR : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-5381801554707744,-5112711476972357),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 1 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-5112711476972357,-4843621399236970),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR04RRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-5112711476972357,-4843621399236970),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR04RRLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-5112711476972357,-4843621399236970),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR04RRLLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-13598483966856393,-12238635570170754),(-5112711476972357,-4843621399236970),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04RRLLL : EfficientHigh.check ruleR04RRLLL boxR04RRLLL = true := by decide +kernel

theorem areaR04RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLL boxR04RRLLL).symm.trans geometryR04RRLLL) hit

def boxR04RRLLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5112711476972357,-4843621399236970),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR04RRLLRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5112711476972357,-4843621399236970),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR04RRLLRLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5112711476972357,-4843621399236970),(-10878787173485114,-9518938776799475),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR04RRLLRLLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5112711476972357,-4843621399236970),(-10878787173485114,-9518938776799475),(-6458161865649292,-5381801554707744),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR04RRLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLLRLLL : EfficientHigh.check ruleR04RRLLRLLL boxR04RRLLRLLL = true := by decide +kernel

theorem areaR04RRLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRLLL boxR04RRLLRLLL).symm.trans geometryR04RRLLRLLL) hit

def boxR04RRLLRLLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5112711476972357,-4843621399236970),(-10878787173485114,-9518938776799475),(-5381801554707744,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR04RRLLRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04RRLLRLLR : EfficientHigh.check ruleR04RRLLRLLR boxR04RRLLRLLR = true := by decide +kernel

theorem areaR04RRLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRLLR boxR04RRLLRLLR).symm.trans geometryR04RRLLRLLR) hit

theorem areaR04RRLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLLRLL 6 hit with left | right
  · exact areaR04RRLLRLLL p w left
  · exact areaR04RRLLRLLR p w right

def boxR04RRLLRLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5112711476972357,-4843621399236970),(-9518938776799475,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR04RRLLRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RRLLRLR : EfficientHigh.check ruleR04RRLLRLR boxR04RRLLRLR = true := by decide +kernel

theorem areaR04RRLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRLR boxR04RRLLRLR).symm.trans geometryR04RRLLRLR) hit

theorem areaR04RRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLLRL 5 hit with left | right
  · exact areaR04RRLLRLL p w left
  · exact areaR04RRLLRLR p w right

def boxR04RRLLRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-12238635570170754,-10878787173485114),(-5112711476972357,-4843621399236970),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]

def ruleR04RRLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR04RRLLRR : EfficientHigh.check ruleR04RRLLRR boxR04RRLLRR = true := by decide +kernel

theorem areaR04RRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLLRR boxR04RRLLRR).symm.trans geometryR04RRLLRR) hit

theorem areaR04RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLLR 7 hit with left | right
  · exact areaR04RRLLRL p w left
  · exact areaR04RRLLRR p w right

theorem areaR04RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRLL 3 hit with left | right
  · exact areaR04RRLLL p w left
  · exact areaR04RRLLR p w right

def boxR04RRLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-5112711476972357,-4843621399236970),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RRLR : EfficientHigh.check ruleR04RRLR boxR04RRLR = true := by decide +kernel

theorem areaR04RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRLR boxR04RRLR).symm.trans geometryR04RRLR) hit

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRL 2 hit with left | right
  · exact areaR04RRLL p w left
  · exact areaR04RRLR p w right

def boxR04RRR : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-5112711476972357,-4843621399236970),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 1 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 4 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 0 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (770,2011,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5381801554707744,-4305441243766195),(-10878787173485114,-5919132151144809),(-6572897731484004,-4305441243766195),(-2719696793371279,0),(0,2888516567275068)]

def boxR05L : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-10878787173485114,-5919132151144809),(-6572897731484004,-4305441243766195),(-2719696793371279,0),(0,2888516567275068)]

def boxR05LL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-10878787173485114,-8398959662314962),(-6572897731484004,-4305441243766195),(-2719696793371279,0),(0,2888516567275068)]

def boxR05LLL : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-10878787173485114,-8398959662314962),(-6572897731484004,-4305441243766195),(-2719696793371279,0),(0,2888516567275068)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit

def boxR05LLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-10878787173485114,-8398959662314962),(-6572897731484004,-4305441243766195),(-2719696793371279,0),(0,2888516567275068)]

def boxR05LLRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-10878787173485114,-8398959662314962),(-6572897731484004,-4305441243766195),(-2719696793371279,0),(0,2888516567275068)]

def ruleR05LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05LLRL : EfficientHigh.check ruleR05LLRL boxR05LLRL = true := by decide +kernel

theorem areaR05LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRL boxR05LLRL).symm.trans geometryR05LLRL) hit

def boxR05LLRR : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-10878787173485114,-8398959662314962),(-6572897731484004,-4305441243766195),(-2719696793371279,0),(0,2888516567275068)]

def ruleR05LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR05LLRR : EfficientHigh.check ruleR05LLRR boxR05LLRR = true := by decide +kernel

theorem areaR05LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLRR boxR05LLRR).symm.trans geometryR05LLRR) hit

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLR 1 hit with left | right
  · exact areaR05LLRL p w left
  · exact areaR05LLRR p w right

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 0 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5381801554707744,-4843621399236970),(-8398959662314962,-5919132151144809),(-6572897731484004,-4305441243766195),(-2719696793371279,0),(0,2888516567275068)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 5 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-4843621399236970,-4305441243766195),(-10878787173485114,-5919132151144809),(-6572897731484004,-4305441243766195),(-2719696793371279,0),(0,2888516567275068)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (770,2011,5,0) = some boxR05 := by native_decide

def boxR06 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-5381801554707744),(-10878787173485114,-5439393586742557),(-7284357665641545,-4305441243766195),(-2719696793371279,0),(0,3375808208684377)]

def boxR06L : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-5919981710178518),(-10878787173485114,-5439393586742557),(-7284357665641545,-4305441243766195),(-2719696793371279,0),(0,3375808208684377)]

def boxR06LL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-5919981710178518),(-10878787173485114,-8159090380113836),(-7284357665641545,-4305441243766195),(-2719696793371279,0),(0,3375808208684377)]

def boxR06LLL : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-5919981710178518),(-10878787173485114,-8159090380113836),(-7284357665641545,-4305441243766195),(-2719696793371279,0),(0,3375808208684377)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit

def boxR06LLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-5919981710178518),(-10878787173485114,-8159090380113836),(-7284357665641545,-4305441243766195),(-2719696793371279,0),(0,3375808208684377)]

def boxR06LLRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-5919981710178518),(-10878787173485114,-8159090380113836),(-7284357665641545,-4305441243766195),(-2719696793371279,0),(0,1687904104342188)]

def ruleR06LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06LLRL : EfficientHigh.check ruleR06LLRL boxR06LLRL = true := by decide +kernel

theorem areaR06LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLRL boxR06LLRL).symm.trans geometryR06LLRL) hit

def boxR06LLRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-5919981710178518),(-10878787173485114,-8159090380113836),(-7284357665641545,-4305441243766195),(-2719696793371279,0),(1687904104342188,3375808208684377)]

def ruleR06LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06LLRR : EfficientHigh.check ruleR06LLRR boxR06LLRR = true := by decide +kernel

theorem areaR06LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLRR boxR06LLRR).symm.trans geometryR06LLRR) hit

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LLR 8 hit with left | right
  · exact areaR06LLRL p w left
  · exact areaR06LLRR p w right

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 0 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6458161865649292,-5919981710178518),(-8159090380113836,-5439393586742557),(-7284357665641545,-4305441243766195),(-2719696793371279,0),(0,3375808208684377)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 5 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-10878787173485114,-5439393586742557),(-7284357665641545,-4305441243766195),(-2719696793371279,0),(0,3375808208684377)]

def boxR06RL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-10878787173485114,-8159090380113836),(-7284357665641545,-4305441243766195),(-2719696793371279,0),(0,3375808208684377)]

def boxR06RLL : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-10878787173485114,-8159090380113836),(-7284357665641545,-4305441243766195),(-2719696793371279,0),(0,3375808208684377)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit

def boxR06RLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-10878787173485114,-8159090380113836),(-7284357665641545,-4305441243766195),(-2719696793371279,0),(0,3375808208684377)]

def boxR06RLRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-10878787173485114,-8159090380113836),(-7284357665641545,-4305441243766195),(-2719696793371279,0),(0,1687904104342188)]

def ruleR06RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06RLRL : EfficientHigh.check ruleR06RLRL boxR06RLRL = true := by decide +kernel

theorem areaR06RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRL boxR06RLRL).symm.trans geometryR06RLRL) hit

def boxR06RLRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-10878787173485114,-8159090380113836),(-7284357665641545,-4305441243766195),(-2719696793371279,0),(1687904104342188,3375808208684377)]

def ruleR06RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RLRR : EfficientHigh.check ruleR06RLRR boxR06RLRR = true := by decide +kernel

theorem areaR06RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLRR boxR06RLRR).symm.trans geometryR06RLRR) hit

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RLR 8 hit with left | right
  · exact areaR06RLRL p w left
  · exact areaR06RLRR p w right

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 0 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-5919981710178518,-5381801554707744),(-8159090380113836,-5439393586742557),(-7284357665641545,-4305441243766195),(-2719696793371279,0),(0,3375808208684377)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 5 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (770,2011,6,0) = some boxR06 := by native_decide

def boxR07 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6458161865649292),(-10878787173485114,-5439393586742557),(-7982096392742384,-4305441243766195),(-2719696793371279,0),(0,3542799521139454)]

def boxR07L : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-10878787173485114,-5439393586742557),(-7982096392742384,-4305441243766195),(-2719696793371279,0),(0,3542799521139454)]

def boxR07LL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-7982096392742384,-4305441243766195),(-2719696793371279,0),(0,3542799521139454)]

def boxR07LLL : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-7982096392742384,-4305441243766195),(-2719696793371279,0),(0,3542799521139454)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit

def boxR07LLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-7982096392742384,-4305441243766195),(-2719696793371279,0),(0,3542799521139454)]

def boxR07LLRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-7982096392742384,-6143768818254290),(-2719696793371279,0),(0,3542799521139454)]

def ruleR07LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07LLRL : EfficientHigh.check ruleR07LLRL boxR07LLRL = true := by decide +kernel

theorem areaR07LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLRL boxR07LLRL).symm.trans geometryR07LLRL) hit

def boxR07LLRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-10878787173485114,-8159090380113836),(-6143768818254290,-4305441243766195),(-2719696793371279,0),(0,3542799521139454)]

def ruleR07LLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07LLRR : EfficientHigh.check ruleR07LLRR boxR07LLRR = true := by decide +kernel

theorem areaR07LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLRR boxR07LLRR).symm.trans geometryR07LLRR) hit

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LLR 6 hit with left | right
  · exact areaR07LLRL p w left
  · exact areaR07LLRR p w right

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 0 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-7982096392742384,-4305441243766195),(-2719696793371279,0),(0,3542799521139454)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 4]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 5 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-10878787173485114,-5439393586742557),(-7982096392742384,-4305441243766195),(-2719696793371279,0),(0,3542799521139454)]

def boxR07RL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-10878787173485114,-8159090380113836),(-7982096392742384,-4305441243766195),(-2719696793371279,0),(0,3542799521139454)]

def boxR07RLL : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-10878787173485114,-8159090380113836),(-7982096392742384,-4305441243766195),(-2719696793371279,0),(0,3542799521139454)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit

def boxR07RLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-10878787173485114,-8159090380113836),(-7982096392742384,-4305441243766195),(-2719696793371279,0),(0,3542799521139454)]

def boxR07RLRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-10878787173485114,-8159090380113836),(-7982096392742384,-6143768818254290),(-2719696793371279,0),(0,3542799521139454)]

def ruleR07RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RLRL : EfficientHigh.check ruleR07RLRL boxR07RLRL = true := by decide +kernel

theorem areaR07RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRL boxR07RLRL).symm.trans geometryR07RLRL) hit

def boxR07RLRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-10878787173485114,-8159090380113836),(-6143768818254290,-4305441243766195),(-2719696793371279,0),(0,3542799521139454)]

def ruleR07RLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR07RLRR : EfficientHigh.check ruleR07RLRR boxR07RLRR = true := by decide +kernel

theorem areaR07RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLRR boxR07RLRR).symm.trans geometryR07RLRR) hit

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RLR 6 hit with left | right
  · exact areaR07RLRL p w left
  · exact areaR07RLRR p w right

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 0 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-6996342021120067,-6458161865649292),(-8159090380113836,-5439393586742557),(-7982096392742384,-4305441243766195),(-2719696793371279,0),(0,3542799521139454)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 5 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (770,2011,7,0) = some boxR07 := by native_decide

def boxR08 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-7534522176590841),(-10878787173485114,-5439393586742557),(-8610882487532389,-4459370676150015),(-2719696793371279,0),(0,3428356929712476)]

def boxR08L : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-8072702332061615),(-10878787173485114,-5439393586742557),(-8610882487532389,-4459370676150015),(-2719696793371279,0),(0,3428356929712476)]

def boxR08LL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-8610882487532389,-4459370676150015),(-2719696793371279,0),(0,3428356929712476)]

def boxR08LLL : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-8610882487532389,-4459370676150015),(-2719696793371279,0),(0,3428356929712476)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit

def boxR08LLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-8610882487532389,-4459370676150015),(-2719696793371279,0),(0,3428356929712476)]

def boxR08LLRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-8610882487532389,-6535126581841202),(-2719696793371279,0),(0,3428356929712476)]

def ruleR08LLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 12]⟩,(.cut 1 4 true (.side 7 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done .done) .done)

theorem geometryR08LLRL : EfficientHigh.check ruleR08LLRL boxR08LLRL = true := by decide +kernel

theorem areaR08LLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRL boxR08LLRL).symm.trans geometryR08LLRL) hit

def boxR08LLRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-8072702332061615),(-10878787173485114,-8159090380113836),(-6535126581841202,-4459370676150015),(-2719696793371279,0),(0,3428356929712476)]

def boxR08LLRRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-8341792409797002),(-10878787173485114,-8159090380113836),(-6535126581841202,-4459370676150015),(-2719696793371279,0),(0,3428356929712476)]

def ruleR08LLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08LLRRL : EfficientHigh.check ruleR08LLRRL boxR08LLRRL = true := by decide +kernel

theorem areaR08LLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRRL boxR08LLRRL).symm.trans geometryR08LLRRL) hit

def boxR08LLRRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8341792409797002,-8072702332061615),(-10878787173485114,-8159090380113836),(-6535126581841202,-4459370676150015),(-2719696793371279,0),(0,3428356929712476)]

def ruleR08LLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 12, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (1,0) .done .done))

theorem geometryR08LLRRR : EfficientHigh.check ruleR08LLRRR boxR08LLRRR = true := by decide +kernel

theorem areaR08LLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLRRR boxR08LLRRR).symm.trans geometryR08LLRRR) hit

theorem areaR08LLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLRR 4 hit with left | right
  · exact areaR08LLRRL p w left
  · exact areaR08LLRRR p w right

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LLR 6 hit with left | right
  · exact areaR08LLRL p w left
  · exact areaR08LLRR p w right

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 0 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8610882487532389,-8072702332061615),(-8159090380113836,-5439393586742557),(-8610882487532389,-4459370676150015),(-2719696793371279,0),(0,3428356929712476)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 5 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8072702332061615,-7534522176590841),(-10878787173485114,-5439393586742557),(-8610882487532389,-4459370676150015),(-2719696793371279,0),(0,3428356929712476)]

def boxR08RL : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-4459370676150015),(-2719696793371279,0),(0,3428356929712476)]

def boxR08RLL : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-4459370676150015),(-2719696793371279,0),(0,3428356929712476)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit

def boxR08RLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-4459370676150015),(-2719696793371279,0),(0,3428356929712476)]

def boxR08RLRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-8610882487532389,-6535126581841202),(-2719696793371279,0),(0,3428356929712476)]

def ruleR08RLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR08RLRL : EfficientHigh.check ruleR08RLRL boxR08RLRL = true := by decide +kernel

theorem areaR08RLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRL boxR08RLRL).symm.trans geometryR08RLRL) hit

def boxR08RLRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8072702332061615,-7534522176590841),(-10878787173485114,-8159090380113836),(-6535126581841202,-4459370676150015),(-2719696793371279,0),(0,3428356929712476)]

def boxR08RLRRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8072702332061615,-7803612254326228),(-10878787173485114,-8159090380113836),(-6535126581841202,-4459370676150015),(-2719696793371279,0),(0,3428356929712476)]

def ruleR08RLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 5, 12, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,3) .done (.branch (1,0) (.branch (0,0) .done .done) .done))

theorem geometryR08RLRRL : EfficientHigh.check ruleR08RLRRL boxR08RLRRL = true := by decide +kernel

theorem areaR08RLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRL boxR08RLRRL).symm.trans geometryR08RLRRL) hit

def boxR08RLRRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-7803612254326228,-7534522176590841),(-10878787173485114,-8159090380113836),(-6535126581841202,-4459370676150015),(-2719696793371279,0),(0,3428356929712476)]

def boxR08RLRRRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-7803612254326228,-7534522176590841),(-10878787173485114,-8159090380113836),(-6535126581841202,-4459370676150015),(-2719696793371279,0),(0,1714178464856238)]

def ruleR08RLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 5, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRRL : EfficientHigh.check ruleR08RLRRRL boxR08RLRRRL = true := by decide +kernel

theorem areaR08RLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRRL boxR08RLRRRL).symm.trans geometryR08RLRRRL) hit

def boxR08RLRRRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-7803612254326228,-7534522176590841),(-10878787173485114,-8159090380113836),(-6535126581841202,-4459370676150015),(-2719696793371279,0),(1714178464856238,3428356929712476)]

def ruleR08RLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RLRRRR : EfficientHigh.check ruleR08RLRRRR boxR08RLRRRR = true := by decide +kernel

theorem areaR08RLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLRRRR boxR08RLRRRR).symm.trans geometryR08RLRRRR) hit

theorem areaR08RLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRRR 8 hit with left | right
  · exact areaR08RLRRRL p w left
  · exact areaR08RLRRRR p w right

theorem areaR08RLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLRR 4 hit with left | right
  · exact areaR08RLRRL p w left
  · exact areaR08RLRRR p w right

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RLR 6 hit with left | right
  · exact areaR08RLRL p w left
  · exact areaR08RLRR p w right

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 0 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-8072702332061615,-7534522176590841),(-8159090380113836,-5439393586742557),(-8610882487532389,-4459370676150015),(-2719696793371279,0),(0,3428356929712476)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 5, 12, 4]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 5 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (770,2011,8,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(0,3537118876014220),(-5439393586742557,-4079545190056918),(-6533340274085002,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-5337241859130628),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨23268311245597440,[9, 2, 1, 3, 12]⟩,.terminal⟩,⟨⟨32052879452288768,[2, 1, 11, 3, 12, 9]⟩,.terminal⟩,⟨⟨16736403340041728,[2, 1, 3, 4, 12, 9]⟩,.terminal⟩] (.branch (0,3) (.branch (2,1) (.branch (2,0) .done (.branch (0,0) .done .done)) .done) .done)

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (770,3041,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-6996342021120067,-6458161865649292),(-8159090380113836,-5439393586742557),(-7962325230090257,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (770,3072,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-7534522176590841,-6996342021120067),(-8159090380113836,-5439393586742557),(-8314039067165324,-4306821867267960),(-5439393586742557,0),(0,2152720621883097)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (770,3072,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(56593902016227524,58951981266903670),(353711887601422013,360786125353450453),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-8610882487532389,-6458161865649292),(-10878787173485114,-5439393586742557),(-8610882487532389,-5324432901214446),(-5439393586742557,0),(0,2152720621883097)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (770,3072,12,0) = some boxR12 := by native_decide

def boxR13 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6535409768185772,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def boxR13L : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6535409768185772,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit

def boxR13R : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6535409768185772,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR13RL : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6535409768185772,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit

def boxR13RR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6535409768185772,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR13RRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6535409768185772,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR13RRLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6535409768185772,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR13RRLL : EfficientHigh.check ruleR13RRLL boxR13RRLL = true := by decide +kernel

theorem areaR13RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLL boxR13RRLL).symm.trans geometryR13RRLL) hit

def boxR13RRLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6535409768185772,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13RRLR : EfficientHigh.check ruleR13RRLR boxR13RRLR = true := by decide +kernel

theorem areaR13RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRLR boxR13RRLR).symm.trans geometryR13RRLR) hit

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RRL 2 hit with left | right
  · exact areaR13RRLL p w left
  · exact areaR13RRLR p w right

def boxR13RRR : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195),(-8159090380113836,-5439393586742557),(-6535409768185772,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 1 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 0 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 7 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (770,3085,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-6898592291927915,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def boxR14L : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-6898592291927915,-4305441243766195),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-6898592291927915,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RL : Box := [(57772941641565597,58362461454234633),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-6898592291927915,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit

def boxR14RR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-5381801554707744,-4843621399236970),(-8159090380113836,-5439393586742557),(-6898592291927915,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-5381801554707744,-5112711476972357),(-8159090380113836,-5439393586742557),(-6898592291927915,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RRLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-5381801554707744,-5112711476972357),(-8159090380113836,-5439393586742557),(-6898592291927915,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RRLLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-5381801554707744,-5112711476972357),(-8159090380113836,-5439393586742557),(-6898592291927915,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RRLLL : EfficientHigh.check ruleR14RRLLL boxR14RRLLL = true := by decide +kernel

theorem areaR14RRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLL boxR14RRLLL).symm.trans geometryR14RRLLL) hit

def boxR14RRLLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-5381801554707744,-5112711476972357),(-8159090380113836,-5439393586742557),(-6898592291927915,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14RRLLR : EfficientHigh.check ruleR14RRLLR boxR14RRLLR = true := by decide +kernel

theorem areaR14RRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLLR boxR14RRLLR).symm.trans geometryR14RRLLR) hit

theorem areaR14RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRLL 2 hit with left | right
  · exact areaR14RRLLL p w left
  · exact areaR14RRLLR p w right

def boxR14RRLR : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-5381801554707744,-5112711476972357),(-8159090380113836,-5439393586742557),(-6898592291927915,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RRLR : EfficientHigh.check ruleR14RRLR boxR14RRLR = true := by decide +kernel

theorem areaR14RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRLR boxR14RRLR).symm.trans geometryR14RRLR) hit

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRL 1 hit with left | right
  · exact areaR14RRLL p w left
  · exact areaR14RRLR p w right

def boxR14RRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-5112711476972357,-4843621399236970),(-8159090380113836,-5439393586742557),(-6898592291927915,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RRRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-5112711476972357,-4843621399236970),(-8159090380113836,-5439393586742557),(-6898592291927915,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RRRLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-5112711476972357,-4843621399236970),(-8159090380113836,-5439393586742557),(-6898592291927915,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RRRLLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-5112711476972357,-4843621399236970),(-8159090380113836,-6799241983428197),(-6898592291927915,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def boxR14RRRLLLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-5112711476972357,-4843621399236970),(-8159090380113836,-6799241983428197),(-6898592291927915,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR14RRRLLLLL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-5112711476972357,-4843621399236970),(-8159090380113836,-6799241983428197),(-6898592291927915,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR14RRRLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RRRLLLLL : EfficientHigh.check ruleR14RRRLLLLL boxR14RRRLLLLL = true := by decide +kernel

theorem areaR14RRRLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLLLLL boxR14RRRLLLLL).symm.trans geometryR14RRRLLLLL) hit

def boxR14RRRLLLLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-5112711476972357,-4843621399236970),(-8159090380113836,-6799241983428197),(-6898592291927915,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def boxR14RRRLLLLRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-5112711476972357,-4843621399236970),(-8159090380113836,-6799241983428197),(-6898592291927915,-5602016767847055),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR14RRRLLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RRRLLLLRL : EfficientHigh.check ruleR14RRRLLLLRL boxR14RRRLLLLRL = true := by decide +kernel

theorem areaR14RRRLLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLLLLRL boxR14RRRLLLLRL).symm.trans geometryR14RRRLLLLRL) hit

def boxR14RRRLLLLRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-5112711476972357,-4843621399236970),(-8159090380113836,-6799241983428197),(-5602016767847055,-4305441243766195),(-2719696793371279,-1359848396685640),(0,2152720621883097)]

def ruleR14RRRLLLLRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RRRLLLLRR : EfficientHigh.check ruleR14RRRLLLLRR boxR14RRRLLLLRR = true := by decide +kernel

theorem areaR14RRRLLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLLLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLLLLRR boxR14RRRLLLLRR).symm.trans geometryR14RRRLLLLRR) hit

theorem areaR14RRRLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRLLLLR 6 hit with left | right
  · exact areaR14RRRLLLLRL p w left
  · exact areaR14RRRLLLLRR p w right

theorem areaR14RRRLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRLLLL 3 hit with left | right
  · exact areaR14RRRLLLLL p w left
  · exact areaR14RRRLLLLR p w right

def boxR14RRRLLLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-5112711476972357,-4843621399236970),(-8159090380113836,-6799241983428197),(-6898592291927915,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]

def boxR14RRRLLLRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-5112711476972357,-4843621399236970),(-8159090380113836,-6799241983428197),(-6898592291927915,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]

def ruleR14RRRLLLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14RRRLLLRL : EfficientHigh.check ruleR14RRRLLLRL boxR14RRRLLLRL = true := by decide +kernel

theorem areaR14RRRLLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLLLRL boxR14RRRLLLRL).symm.trans geometryR14RRRLLLRL) hit

def boxR14RRRLLLRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-5112711476972357,-4843621399236970),(-8159090380113836,-6799241983428197),(-6898592291927915,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]

def boxR14RRRLLLRRL : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-5112711476972357,-4843621399236970),(-8159090380113836,-6799241983428197),(-6898592291927915,-5602016767847055),(-1359848396685640,0),(0,2152720621883097)]

def ruleR14RRRLLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RRRLLLRRL : EfficientHigh.check ruleR14RRRLLLRRL boxR14RRRLLLRRL = true := by decide +kernel

theorem areaR14RRRLLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLLLRRL boxR14RRRLLLRRL).symm.trans geometryR14RRRLLLRRL) hit

def boxR14RRRLLLRRR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-9518938776799475,-8159090380113836),(-5112711476972357,-4843621399236970),(-8159090380113836,-6799241983428197),(-5602016767847055,-4305441243766195),(-1359848396685640,0),(0,2152720621883097)]

def ruleR14RRRLLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RRRLLLRRR : EfficientHigh.check ruleR14RRRLLLRRR boxR14RRRLLLRRR = true := by decide +kernel

theorem areaR14RRRLLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLLLRRR boxR14RRRLLLRRR).symm.trans geometryR14RRRLLLRRR) hit

theorem areaR14RRRLLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRLLLRR 6 hit with left | right
  · exact areaR14RRRLLLRRL p w left
  · exact areaR14RRRLLLRRR p w right

theorem areaR14RRRLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRLLLR 3 hit with left | right
  · exact areaR14RRRLLLRL p w left
  · exact areaR14RRRLLLRR p w right

theorem areaR14RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRLLL 7 hit with left | right
  · exact areaR14RRRLLLL p w left
  · exact areaR14RRRLLLR p w right

def boxR14RRRLLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(0,3537118876014220),(-10878787173485114,-8159090380113836),(-5112711476972357,-4843621399236970),(-6799241983428197,-5439393586742557),(-6898592291927915,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR14RRRLLR : EfficientHigh.check ruleR14RRRLLR boxR14RRRLLR = true := by decide +kernel

theorem areaR14RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLLR boxR14RRRLLR).symm.trans geometryR14RRRLLR) hit

theorem areaR14RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRLL 5 hit with left | right
  · exact areaR14RRRLLL p w left
  · exact areaR14RRRLLR p w right

def boxR14RRRLR : Box := [(58362461454234633,58951981266903670),(339563412097365133,343100530973379353),(3537118876014220,7074237752028440),(-10878787173485114,-8159090380113836),(-5112711476972357,-4843621399236970),(-8159090380113836,-5439393586742557),(-6898592291927915,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR14RRRLR : EfficientHigh.check ruleR14RRRLR boxR14RRRLR = true := by decide +kernel

theorem areaR14RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRLR boxR14RRRLR).symm.trans geometryR14RRRLR) hit

theorem areaR14RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRRL 2 hit with left | right
  · exact areaR14RRRLL p w left
  · exact areaR14RRRLR p w right

def boxR14RRRR : Box := [(58362461454234633,58951981266903670),(343100530973379353,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-5112711476972357,-4843621399236970),(-8159090380113836,-5439393586742557),(-6898592291927915,-4305441243766195),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR14RRRR : EfficientHigh.check ruleR14RRRR boxR14RRRR = true := by decide +kernel

theorem areaR14RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRRR boxR14RRRR).symm.trans geometryR14RRRR) hit

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RRR 1 hit with left | right
  · exact areaR14RRRL p w left
  · exact areaR14RRRR p w right

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 4 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 0 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (770,3085,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(57772941641565597,58951981266903670),(339563412097365133,346637649849393573),(0,7074237752028440),(-10878787173485114,-8159090380113836),(-5919981710178518,-5381801554707744),(-8159090380113836,-5439393586742557),(-7260093712001153,-4305441243766195),(-5439393586742557,0),(0,2152720621883097)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 7, 1, 11, 8, 4, 12]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (770,3085,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0770B001
