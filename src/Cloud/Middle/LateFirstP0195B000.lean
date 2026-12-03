import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0195B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR00L : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR00LL : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR00LLL : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR00LLLL : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def boxR00LLLLL : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,1359848396685639),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def boxR00LLLLLL : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,679924198342819),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def boxR00LLLLLLL : Box := [(56593902016227524,58951981266903670),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,679924198342819),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00LLLLLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 4, 10]⟩,.terminal⟩] .done

theorem geometryR00LLLLLLL : EfficientHigh.check ruleR00LLLLLLL boxR00LLLLLLL = true := by decide +kernel

theorem areaR00LLLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLLLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLLLLLL boxR00LLLLLLL).symm.trans geometryR00LLLLLLL) hit

def boxR00LLLLLLR : Box := [(58951981266903670,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,679924198342819),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00LLLLLLR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00LLLLLLR : EfficientHigh.check ruleR00LLLLLLR boxR00LLLLLLR = true := by decide +kernel

theorem areaR00LLLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLLLLLR boxR00LLLLLLR).symm.trans geometryR00LLLLLLR) hit

theorem areaR00LLLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLLLLL 0 hit with left | right
  · exact areaR00LLLLLLL p w left
  · exact areaR00LLLLLLR p w right

def boxR00LLLLLR : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(679924198342819,1359848396685639),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00LLLLLR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00LLLLLR : EfficientHigh.check ruleR00LLLLLR boxR00LLLLLR = true := by decide +kernel

theorem areaR00LLLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLLLLR boxR00LLLLLR).symm.trans geometryR00LLLLLR) hit

theorem areaR00LLLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLLLL 3 hit with left | right
  · exact areaR00LLLLLL p w left
  · exact areaR00LLLLLR p w right

def boxR00LLLLR : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00LLLLR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00LLLLR : EfficientHigh.check ruleR00LLLLR boxR00LLLLR = true := by decide +kernel

theorem areaR00LLLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLLLR boxR00LLLLR).symm.trans geometryR00LLLLR) hit

theorem areaR00LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLLL 3 hit with left | right
  · exact areaR00LLLLL p w left
  · exact areaR00LLLLR p w right

def boxR00LLLR : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR00LLLRL : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,1359848396685639),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR00LLLRLL : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,679924198342819),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR00LLLRLLL : Box := [(56593902016227524,58951981266903670),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,679924198342819),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00LLLRLLL : FullHigh.Rule := .corner [⟨⟨30322265365093376,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨41735328672834560,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00LLLRLLL : EfficientHigh.check ruleR00LLLRLLL boxR00LLLRLLL = true := by decide +kernel

theorem areaR00LLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLLRLLL boxR00LLLRLLL).symm.trans geometryR00LLLRLLL) hit

def boxR00LLLRLLR : Box := [(58951981266903670,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,679924198342819),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00LLLRLLR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00LLLRLLR : EfficientHigh.check ruleR00LLLRLLR boxR00LLLRLLR = true := by decide +kernel

theorem areaR00LLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLLRLLR boxR00LLLRLLR).symm.trans geometryR00LLLRLLR) hit

theorem areaR00LLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLLRLL 0 hit with left | right
  · exact areaR00LLLRLLL p w left
  · exact areaR00LLLRLLR p w right

def boxR00LLLRLR : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(679924198342819,1359848396685639),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00LLLRLR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00LLLRLR : EfficientHigh.check ruleR00LLLRLR boxR00LLLRLR = true := by decide +kernel

theorem areaR00LLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLLRLR boxR00LLLRLR).symm.trans geometryR00LLLRLR) hit

theorem areaR00LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLLRL 3 hit with left | right
  · exact areaR00LLLRLL p w left
  · exact areaR00LLLRLR p w right

def boxR00LLLRR : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00LLLRR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00LLLRR : EfficientHigh.check ruleR00LLLRR boxR00LLLRR = true := by decide +kernel

theorem areaR00LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLLRR boxR00LLLRR).symm.trans geometryR00LLLRR) hit

theorem areaR00LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLLR 3 hit with left | right
  · exact areaR00LLLRL p w left
  · exact areaR00LLLRR p w right

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LLL 6 hit with left | right
  · exact areaR00LLLL p w left
  · exact areaR00LLLR p w right

def boxR00LLR : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,2719696793371278),(-1614540466412324,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 4 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 3 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,61310060517579817),(70742377520284402,84890853024341283),(212227132560853208,226375608064910089),(0,5439393586742556),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (195,243,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR01L : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR01LL : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR01LLL : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR01LLLL : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 12, 1, 3, 4, 10, 11]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR01LLLL : EfficientHigh.check ruleR01LLLL boxR01LLLL = true := by decide +kernel

theorem areaR01LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLL boxR01LLLL).symm.trans geometryR01LLLL) hit

def boxR01LLLR : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1614540466412324),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01LLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR01LLLR : EfficientHigh.check ruleR01LLLR boxR01LLLR = true := by decide +kernel

theorem areaR01LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLLR boxR01LLLR).symm.trans geometryR01LLLR) hit

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LLL 6 hit with left | right
  · exact areaR01LLLL p w left
  · exact areaR01LLLR p w right

def boxR01LLR : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,2719696793371278),(-1614540466412324,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 4 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 3 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,5439393586742556),(-1076360310941549,0),(-16318180760227671,-10878787173485114),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (195,243,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR02L : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR02LL : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR02LLL : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR02LLLL : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 3, 4, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 1 5 true (.side 10 true) .terminal .terminal))⟩] .done

theorem geometryR02LLLL : EfficientHigh.check ruleR02LLLL boxR02LLLL = true := by decide +kernel

theorem areaR02LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLL boxR02LLLL).symm.trans geometryR02LLLL) hit

def boxR02LLLR : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR02LLLRL : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,1359848396685639),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR02LLLRLL : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,679924198342819),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR02LLLRLLL : Box := [(56593902016227524,58951981266903670),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,679924198342819),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02LLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 12, 1, 7, 10, 11]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 5 true (.side 5 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR02LLLRLLL : EfficientHigh.check ruleR02LLLRLLL boxR02LLLRLLL = true := by decide +kernel

theorem areaR02LLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLRLLL boxR02LLLRLLL).symm.trans geometryR02LLLRLLL) hit

def boxR02LLLRLLR : Box := [(58951981266903670,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,679924198342819),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02LLLRLLR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02LLLRLLR : EfficientHigh.check ruleR02LLLRLLR boxR02LLLRLLR = true := by decide +kernel

theorem areaR02LLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLRLLR boxR02LLLRLLR).symm.trans geometryR02LLLRLLR) hit

theorem areaR02LLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLLRLL 0 hit with left | right
  · exact areaR02LLLRLLL p w left
  · exact areaR02LLLRLLR p w right

def boxR02LLLRLR : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(679924198342819,1359848396685639),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02LLLRLR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02LLLRLR : EfficientHigh.check ruleR02LLLRLR boxR02LLLRLR = true := by decide +kernel

theorem areaR02LLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLRLR boxR02LLLRLR).symm.trans geometryR02LLLRLR) hit

theorem areaR02LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLLRL 3 hit with left | right
  · exact areaR02LLLRLL p w left
  · exact areaR02LLLRLR p w right

def boxR02LLLRR : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02LLLRR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02LLLRR : EfficientHigh.check ruleR02LLLRR boxR02LLLRR = true := by decide +kernel

theorem areaR02LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLLRR boxR02LLLRR).symm.trans geometryR02LLLRR) hit

theorem areaR02LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLLR 3 hit with left | right
  · exact areaR02LLLRL p w left
  · exact areaR02LLLRR p w right

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LLL 6 hit with left | right
  · exact areaR02LLLL p w left
  · exact areaR02LLLR p w right

def boxR02LLR : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,2719696793371278),(-1614540466412324,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02LLR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02LLR : EfficientHigh.check ruleR02LLR boxR02LLR = true := by decide +kernel

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLR boxR02LLR).symm.trans geometryR02LLR) hit

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 4 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 3 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,5439393586742556),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (195,243,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR03L : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR03LL : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 7, 4, 10]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit

def boxR03LR : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 3 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(56593902016227524,61310060517579817),(84890853024341283,99039328528398163),(212227132560853208,226375608064910089),(0,5439393586742556),(-1076360310941549,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (195,243,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR04L : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LLL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LLLL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 3, 4, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR04LLLL : EfficientHigh.check ruleR04LLLL boxR04LLLL = true := by decide +kernel

theorem areaR04LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLL boxR04LLLL).symm.trans geometryR04LLLL) hit

def boxR04LLLR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LLLRL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,1359848396685639),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LLLRLL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,679924198342819),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR04LLLRLLL : Box := [(56593902016227524,58951981266903670),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,679924198342819),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04LLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 10]⟩,.terminal⟩] .done

theorem geometryR04LLLRLLL : EfficientHigh.check ruleR04LLLRLLL boxR04LLLRLLL = true := by decide +kernel

theorem areaR04LLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLRLLL boxR04LLLRLLL).symm.trans geometryR04LLLRLLL) hit

def boxR04LLLRLLR : Box := [(58951981266903670,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,679924198342819),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04LLLRLLR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR04LLLRLLR : EfficientHigh.check ruleR04LLLRLLR boxR04LLLRLLR = true := by decide +kernel

theorem areaR04LLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLRLLR boxR04LLLRLLR).symm.trans geometryR04LLLRLLR) hit

theorem areaR04LLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLLRLL 0 hit with left | right
  · exact areaR04LLLRLLL p w left
  · exact areaR04LLLRLLR p w right

def boxR04LLLRLR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(679924198342819,1359848396685639),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04LLLRLR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR04LLLRLR : EfficientHigh.check ruleR04LLLRLR boxR04LLLRLR = true := by decide +kernel

theorem areaR04LLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLRLR boxR04LLLRLR).symm.trans geometryR04LLLRLR) hit

theorem areaR04LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLLRL 3 hit with left | right
  · exact areaR04LLLRLL p w left
  · exact areaR04LLLRLR p w right

def boxR04LLLRR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04LLLRR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR04LLLRR : EfficientHigh.check ruleR04LLLRR boxR04LLLRR = true := by decide +kernel

theorem areaR04LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLLRR boxR04LLLRR).symm.trans geometryR04LLLRR) hit

theorem areaR04LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLLR 3 hit with left | right
  · exact areaR04LLLRL p w left
  · exact areaR04LLLRR p w right

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LLL 6 hit with left | right
  · exact areaR04LLLL p w left
  · exact areaR04LLLR p w right

def boxR04LLR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,2719696793371278),(-1614540466412324,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 4 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 3 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,5439393586742556),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (195,243,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05L : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,5439393586742556),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LLL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1614540466412324),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LLLL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1614540466412324),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1, 3, 4, 10, 11]⟩,(.cut 1 5 true (.side 2 true) .terminal (.cut 2 5 true (.side 11 true) .terminal .terminal))⟩] .done

theorem geometryR05LLLL : EfficientHigh.check ruleR05LLLL boxR05LLLL = true := by decide +kernel

theorem areaR05LLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLL boxR05LLLL).symm.trans geometryR05LLLL) hit

def boxR05LLLR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,2719696793371278),(-2152720621883098,-1614540466412324),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LLLRL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,1359848396685639),(-2152720621883098,-1614540466412324),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LLLRLL : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,679924198342819),(-2152720621883098,-1614540466412324),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def boxR05LLLRLLL : Box := [(56593902016227524,58951981266903670),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,679924198342819),(-2152720621883098,-1614540466412324),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LLLRLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 4, 10]⟩,.terminal⟩] .done

theorem geometryR05LLLRLLL : EfficientHigh.check ruleR05LLLRLLL boxR05LLLRLLL = true := by decide +kernel

theorem areaR05LLLRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRLLL boxR05LLLRLLL).symm.trans geometryR05LLLRLLL) hit

def boxR05LLLRLLR : Box := [(58951981266903670,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,679924198342819),(-2152720621883098,-1614540466412324),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LLLRLLR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05LLLRLLR : EfficientHigh.check ruleR05LLLRLLR boxR05LLLRLLR = true := by decide +kernel

theorem areaR05LLLRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRLLR boxR05LLLRLLR).symm.trans geometryR05LLLRLLR) hit

theorem areaR05LLLRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLRLL 0 hit with left | right
  · exact areaR05LLLRLLL p w left
  · exact areaR05LLLRLLR p w right

def boxR05LLLRLR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(679924198342819,1359848396685639),(-2152720621883098,-1614540466412324),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LLLRLR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05LLLRLR : EfficientHigh.check ruleR05LLLRLR boxR05LLLRLR = true := by decide +kernel

theorem areaR05LLLRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRLR boxR05LLLRLR).symm.trans geometryR05LLLRLR) hit

theorem areaR05LLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLRL 3 hit with left | right
  · exact areaR05LLLRLL p w left
  · exact areaR05LLLRLR p w right

def boxR05LLLRR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(1359848396685639,2719696793371278),(-2152720621883098,-1614540466412324),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LLLRR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05LLLRR : EfficientHigh.check ruleR05LLLRR boxR05LLLRR = true := by decide +kernel

theorem areaR05LLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLLRR boxR05LLLRR).symm.trans geometryR05LLLRR) hit

theorem areaR05LLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLLR 3 hit with left | right
  · exact areaR05LLLRL p w left
  · exact areaR05LLLRR p w right

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LLL 6 hit with left | right
  · exact areaR05LLLL p w left
  · exact areaR05LLLR p w right

def boxR05LLR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,2719696793371278),(-1614540466412324,-1076360310941549),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 4 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(2719696793371278,5439393586742556),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 3 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,61310060517579817),(99039328528398163,113187804032455044),(212227132560853208,226375608064910089),(0,5439393586742556),(-1076360310941549,0),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(0,4305441243766194)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨25240843493459200,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨46816750544468736,[0, 2, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (195,243,6,0) = some boxR05 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0195B000
