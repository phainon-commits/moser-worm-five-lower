import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0270B013
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1076360310941548,2152720621883097),(-8159090380113836,-5439393586742557),(373505494664016,4305441243766194),(-2719696793371279,0),(0,4175102026518510)]

def boxR00L : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1076360310941548,1614540466412322),(-8159090380113836,-5439393586742557),(373505494664016,4305441243766194),(-2719696793371279,0),(0,4175102026518510)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-8159090380113836,-5439393586742557),(373505494664016,4305441243766194),(-2719696793371279,0),(0,4175102026518510)]

def boxR00RL : Box := [(4716158501352293,7074237752028440),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-8159090380113836,-5439393586742557),(373505494664016,4305441243766194),(-2719696793371279,0),(0,4175102026518510)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(7074237752028440,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-8159090380113836,-5439393586742557),(373505494664016,4305441243766194),(-2719696793371279,0),(0,4175102026518510)]

def boxR00RRL : Box := [(7074237752028440,8253277377366513),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-8159090380113836,-5439393586742557),(373505494664016,4305441243766194),(-2719696793371279,0),(0,4175102026518510)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(8253277377366513,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-8159090380113836,-5439393586742557),(373505494664016,4305441243766194),(-2719696793371279,0),(0,4175102026518510)]

def boxR00RRRL : Box := [(8253277377366513,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-8159090380113836,-5439393586742557),(373505494664016,4305441243766194),(-2719696793371279,0),(0,2087551013259255)]

def boxR00RRRLL : Box := [(8253277377366513,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1614540466412322,1883630544147709),(-8159090380113836,-5439393586742557),(373505494664016,4305441243766194),(-2719696793371279,0),(0,2087551013259255)]

def ruleR00RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RRRLL : EfficientHigh.check ruleR00RRRLL boxR00RRRLL = true := by decide +kernel

theorem areaR00RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLL boxR00RRRLL).symm.trans geometryR00RRRLL) hit

def boxR00RRRLR : Box := [(8253277377366513,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1883630544147709,2152720621883097),(-8159090380113836,-5439393586742557),(373505494664016,4305441243766194),(-2719696793371279,0),(0,2087551013259255)]

def boxR00RRRLRL : Box := [(8253277377366513,8842797190035550),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1883630544147709,2152720621883097),(-8159090380113836,-5439393586742557),(373505494664016,4305441243766194),(-2719696793371279,0),(0,2087551013259255)]

def ruleR00RRRLRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RRRLRL : EfficientHigh.check ruleR00RRRLRL boxR00RRRLRL = true := by decide +kernel

theorem areaR00RRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLRL boxR00RRRLRL).symm.trans geometryR00RRRLRL) hit

def boxR00RRRLRR : Box := [(8842797190035550,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1883630544147709,2152720621883097),(-8159090380113836,-5439393586742557),(373505494664016,4305441243766194),(-2719696793371279,0),(0,2087551013259255)]

def boxR00RRRLRRL : Box := [(8842797190035550,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(1883630544147709,2152720621883097),(-8159090380113836,-5439393586742557),(373505494664016,4305441243766194),(-2719696793371279,0),(0,2087551013259255)]

def boxR00RRRLRRLL : Box := [(8842797190035550,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(1883630544147709,2152720621883097),(-8159090380113836,-5439393586742557),(373505494664016,2339473369215105),(-2719696793371279,0),(0,2087551013259255)]

def ruleR00RRRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRLRRLL : EfficientHigh.check ruleR00RRRLRRLL boxR00RRRLRRLL = true := by decide +kernel

theorem areaR00RRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLRRLL boxR00RRRLRRLL).symm.trans geometryR00RRRLRRLL) hit

def boxR00RRRLRRLR : Box := [(8842797190035550,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(1883630544147709,2152720621883097),(-8159090380113836,-5439393586742557),(2339473369215105,4305441243766194),(-2719696793371279,0),(0,2087551013259255)]

def ruleR00RRRLRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00RRRLRRLR : EfficientHigh.check ruleR00RRRLRRLR boxR00RRRLRRLR = true := by decide +kernel

theorem areaR00RRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLRRLR boxR00RRRLRRLR).symm.trans geometryR00RRRLRRLR) hit

theorem areaR00RRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRLRRL 6 hit with left | right
  · exact areaR00RRRLRRLL p w left
  · exact areaR00RRRLRRLR p w right

def boxR00RRRLRRR : Box := [(8842797190035550,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-8839014578456656,-8159090380113836),(1883630544147709,2152720621883097),(-8159090380113836,-5439393586742557),(373505494664016,4305441243766194),(-2719696793371279,0),(0,2087551013259255)]

def boxR00RRRLRRRL : Box := [(8842797190035550,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-8839014578456656,-8159090380113836),(1883630544147709,2152720621883097),(-8159090380113836,-5439393586742557),(373505494664016,2339473369215105),(-2719696793371279,0),(0,2087551013259255)]

def ruleR00RRRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRRLRRRL : EfficientHigh.check ruleR00RRRLRRRL boxR00RRRLRRRL = true := by decide +kernel

theorem areaR00RRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLRRRL boxR00RRRLRRRL).symm.trans geometryR00RRRLRRRL) hit

def boxR00RRRLRRRR : Box := [(8842797190035550,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-8839014578456656,-8159090380113836),(1883630544147709,2152720621883097),(-8159090380113836,-5439393586742557),(2339473369215105,4305441243766194),(-2719696793371279,0),(0,2087551013259255)]

def ruleR00RRRLRRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 3, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00RRRLRRRR : EfficientHigh.check ruleR00RRRLRRRR boxR00RRRLRRRR = true := by decide +kernel

theorem areaR00RRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRLRRRR boxR00RRRLRRRR).symm.trans geometryR00RRRLRRRR) hit

theorem areaR00RRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRLRRR 6 hit with left | right
  · exact areaR00RRRLRRRL p w left
  · exact areaR00RRRLRRRR p w right

theorem areaR00RRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRLRR 3 hit with left | right
  · exact areaR00RRRLRRL p w left
  · exact areaR00RRRLRRR p w right

theorem areaR00RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRLR 0 hit with left | right
  · exact areaR00RRRLRL p w left
  · exact areaR00RRRLRR p w right

theorem areaR00RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRRL 4 hit with left | right
  · exact areaR00RRRLL p w left
  · exact areaR00RRRLR p w right

def boxR00RRRR : Box := [(8253277377366513,9432317002704587),(134410517288540364,141484755040568805),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-8159090380113836,-5439393586742557),(373505494664016,4305441243766194),(-2719696793371279,0),(2087551013259255,4175102026518510)]

def ruleR00RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 3, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR00RRRR : EfficientHigh.check ruleR00RRRR boxR00RRRR = true := by decide +kernel

theorem areaR00RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRRR boxR00RRRR).symm.trans geometryR00RRRR) hit

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RRR 8 hit with left | right
  · exact areaR00RRRL p w left
  · exact areaR00RRRR p w right

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 0 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 0 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (270,12379,12,0) = some boxR00 := by native_decide

def boxR01 : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1076360310941548,2152720621883097),(-5439393586742557,-2719696793371279),(227261725260280,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR01L : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1076360310941548,1614540466412322),(-5439393586742557,-2719696793371279),(227261725260280,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(4716158501352293,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-5439393586742557,-2719696793371279),(227261725260280,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RL : Box := [(4716158501352293,7074237752028440),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-5439393586742557,-2719696793371279),(227261725260280,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(7074237752028440,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-5439393586742557,-2719696793371279),(227261725260280,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RRL : Box := [(7074237752028440,8253277377366513),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-5439393586742557,-2719696793371279),(227261725260280,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 3, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit

def boxR01RRR : Box := [(8253277377366513,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-5439393586742557,-2719696793371279),(227261725260280,4305441243766194),(-2719696793371279,0),(0,4305441243766194)]

def boxR01RRRL : Box := [(8253277377366513,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-5439393586742557,-2719696793371279),(227261725260280,4305441243766194),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 5 true (.side 9 true) (.cut 1 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR01RRRL : EfficientHigh.check ruleR01RRRL boxR01RRRL = true := by decide +kernel

theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRL boxR01RRRL).symm.trans geometryR01RRRL) hit

def boxR01RRRR : Box := [(8253277377366513,9432317002704587),(127336279536511924,134410517288540364),(7074237752028440,14148475504056880),(-9518938776799475,-8159090380113836),(1614540466412322,2152720621883097),(-5439393586742557,-2719696793371279),(227261725260280,4305441243766194),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR01RRRR : EfficientHigh.check ruleR01RRRR boxR01RRRR = true := by decide +kernel

theorem areaR01RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRR boxR01RRRR).symm.trans geometryR01RRRR) hit

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRR 8 hit with left | right
  · exact areaR01RRRL p w left
  · exact areaR01RRRR p w right

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 0 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (270,12379,13,0) = some boxR01 := by native_decide

def boxR02 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02L : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,1768559438007110),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨40429186324776960,[0, 2, 3, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31628407713150976,[10, 1, 11, 4, 12, 0, 2]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(1768559438007110,3537118876014220),(-13598483966856393,-10878787173485114),(2152720621883097,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def boxR02RL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(1768559438007110,3537118876014220),(-13598483966856393,-10878787173485114),(2152720621883097,3229080932824645),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨40429186324776960,[0, 2, 3, 10, 1, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨31628407713150976,[10, 1, 11, 4, 12, 0, 2]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(1768559438007110,3537118876014220),(-13598483966856393,-10878787173485114),(3229080932824645,4305441243766194),(-13598483966856393,-10878787173485114),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (270,12445,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR03L : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(0,1768559438007110),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨38233342424772352,[2, 10, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨21765803675807488,[1, 4, 12, 0, 2, 3, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12058447937348096,[4, 0, 2, 3, 10, 1]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(1768559438007110,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def boxR03RL : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(1768559438007110,3537118876014220),(-10878787173485114,-8159090380113836),(2152720621883097,3229080932824645),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨38233342424772352,[2, 10, 1, 11, 4, 12, 0]⟩,.terminal⟩,⟨⟨21765803675807488,[1, 4, 12, 0, 2, 3, 10]⟩,(.cut 0 3 true (.side 4 true) .terminal .terminal)⟩,⟨⟨12058447937348096,[4, 0, 2, 3, 10, 1]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(1768559438007110,3537118876014220),(-10878787173485114,-8159090380113836),(3229080932824645,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(0,2152720621883097)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 4 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (270,12567,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-13598483966856393,-12238635570170754),(2152720621883097,2965207464609635),(-10878787173485114,-8159090380113836),(2836049991904171,4305441243766194),(-2719696793371279,-1359848396685640),(0,1970727638925265)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 3, 10, 1, 11]⟩,.terminal⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (270,12976,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(4716158501352293,5895198126690366),(127336279536511924,127778419396013701),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(6996342021120065,7534522176590839),(-5439393586742557,-4079545190056918),(8610882487532388,9149062643003162),(-5439393586742557,-4079545190056918),(2152720621883097,4254332233466973)]

def boxR05L : Box := [(4716158501352293,5895198126690366),(127336279536511924,127778419396013701),(3537118876014220,7074237752028440),(-8159090380113836,-7479166181771017),(6996342021120065,7534522176590839),(-5439393586742557,-4079545190056918),(8610882487532388,9149062643003162),(-5439393586742557,-4079545190056918),(2152720621883097,4254332233466973)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 2, 8, 1]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(4716158501352293,5895198126690366),(127336279536511924,127778419396013701),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(6996342021120065,7534522176590839),(-5439393586742557,-4079545190056918),(8610882487532388,9149062643003162),(-5439393586742557,-4079545190056918),(2152720621883097,4254332233466973)]

def boxR05RL : Box := [(4716158501352293,5895198126690366),(127336279536511924,127778419396013701),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(6996342021120065,7534522176590839),(-5439393586742557,-4759469388399738),(8610882487532388,9149062643003162),(-5439393586742557,-4079545190056918),(2152720621883097,4254332233466973)]

def boxR05RLL : Box := [(4716158501352293,5895198126690366),(127336279536511924,127778419396013701),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(6996342021120065,7534522176590839),(-5439393586742557,-4759469388399738),(8610882487532388,8879972565267775),(-5439393586742557,-4079545190056918),(2152720621883097,4254332233466973)]

def boxR05RLLL : Box := [(4716158501352293,5895198126690366),(127336279536511924,127778419396013701),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(6996342021120065,7534522176590839),(-5439393586742557,-4759469388399738),(8610882487532388,8879972565267775),(-5439393586742557,-4079545190056918),(2152720621883097,3203526427675035)]

def ruleR05RLLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 8 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR05RLLL : EfficientHigh.check ruleR05RLLL boxR05RLLL = true := by decide +kernel

theorem areaR05RLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLLL boxR05RLLL).symm.trans geometryR05RLLL) hit

def boxR05RLLR : Box := [(4716158501352293,5895198126690366),(127336279536511924,127778419396013701),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(6996342021120065,7534522176590839),(-5439393586742557,-4759469388399738),(8610882487532388,8879972565267775),(-5439393586742557,-4079545190056918),(3203526427675035,4254332233466973)]

def ruleR05RLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 0, 2, 8, 5, 1, 6, 4, 12]⟩,(.cut 0 4 true (.side 0 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR05RLLR : EfficientHigh.check ruleR05RLLR boxR05RLLR = true := by decide +kernel

theorem areaR05RLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLLR boxR05RLLR).symm.trans geometryR05RLLR) hit

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RLL 8 hit with left | right
  · exact areaR05RLLL p w left
  · exact areaR05RLLR p w right

def boxR05RLR : Box := [(4716158501352293,5895198126690366),(127336279536511924,127778419396013701),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(6996342021120065,7534522176590839),(-5439393586742557,-4759469388399738),(8879972565267775,9149062643003162),(-5439393586742557,-4079545190056918),(2152720621883097,4254332233466973)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 2, 8, 1]⟩,.terminal⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(4716158501352293,5895198126690366),(127336279536511924,127778419396013701),(3537118876014220,7074237752028440),(-7479166181771017,-6799241983428197),(6996342021120065,7534522176590839),(-4759469388399738,-4079545190056918),(8610882487532388,9149062643003162),(-5439393586742557,-4079545190056918),(2152720621883097,4254332233466973)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 2, 8, 1]⟩,.terminal⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 5 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (270,13591,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(6996342021120065,7534522176590839),(-5439393586742557,-3001902073797508),(8610882487532388,9149062643003162),(-2719696793371279,-1359848396685640),(1049714853818203,2152720621883097)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (270,13591,2,0) = some boxR06 := by native_decide

def boxR07 : Box := [(4716158501352293,7074237752028440),(127336279536511924,129104838974519034),(3537118876014220,7074237752028440),(-8159090380113836,-6799241983428197),(6996342021120065,7534522176590839),(-5439393586742557,-3203581191446503),(8610882487532388,9149062643003162),(-1359848396685640,0),(1141057942324442,2152720621883097)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 7]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (270,13591,3,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,0),(6458161865649291,8610882487532388),(-8159090380113836,-5439393586742557),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[7, 0, 2, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (270,13842,8,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(170695793364566,4305441243766194)]

def boxR09L : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(170695793364566,4305441243766194)]

def boxR09LL : Box := [(0,4716158501352293),(130873398412526144,132641957850533254),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(170695793364566,4305441243766194)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit

def boxR09LR : Box := [(0,4716158501352293),(132641957850533254,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(170695793364566,4305441243766194)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(170695793364566,4305441243766194)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (270,13843,5,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR10 : FullHigh.Rule := .corner [⟨⟨48273911657913088,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨23783682380014848,[0, 2, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10 : EfficientHigh.check ruleR10 boxR10 = true := by decide +kernel

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10 boxR10).symm.trans geometryR10) hit

theorem source_R10 : stationaryView.lookup (270,13843,16,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-5439393586742557,-2719696793371279),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR11 : FullHigh.Rule := .corner [⟨⟨55857961238767104,[8, 1, 6, 4, 7, 0]⟩,.terminal⟩,⟨⟨5726194965710080,[0, 2, 3, 1, 11, 6, 4, 7]⟩,.terminal⟩,⟨⟨10473437833450752,[7, 0, 9, 2, 3, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR11 : EfficientHigh.check ruleR11 boxR11 = true := by decide +kernel

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11 boxR11).symm.trans geometryR11) hit

theorem source_R11 : stationaryView.lookup (270,13843,23,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR12L : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 3, 1, 11, 6, 4, 7]⟩,(.cut 2 6 true (.side 3 true) .terminal (.cut 1 4 true (.side 7 true) .terminal .terminal))⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(0,4716158501352293),(130873398412526144,134410517288540364),(7074237752028440,14148475504056880),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(-2719696793371279,0),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : stationaryView.lookup (270,13843,25,0) = some boxR12 := by native_decide

def boxR13 : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR13L : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def boxR13LL : Box := [(4716158501352293,9432317002704587),(130873398412526144,132641957850533254),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit

def boxR13LR : Box := [(4716158501352293,9432317002704587),(132641957850533254,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(6458161865649291,7534522176590839),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 1 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(4716158501352293,9432317002704587),(130873398412526144,134410517288540364),(0,7074237752028440),(-2719696793371279,-1359848396685640),(7534522176590839,8610882487532388),(-2719696793371279,0),(4305441243766194,6458161865649291),(-2719696793371279,0),(0,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR13 4 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : stationaryView.lookup (270,13844,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,7585945358000067),(-8159090380113836,-5439393586742557),(5273639503177110,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨32006927326893056,[0, 9, 3, 1, 11, 4]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨27891202937713408,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨12159463773321472,[9, 1, 11, 4, 0]⟩,.terminal⟩] (.branch (2,3) (.branch (2,0) (.branch (2,1) .done .done) .done) .done)

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (270,14580,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(4716158501352293,9432317002704587),(134410517288540364,141484755040568805),(17685594380071100,21222713256085320),(-6799241983428197,-5439393586742557),(4305441243766194,7333948422434387),(-5439393586742557,-2719696793371279),(6209661885122271,8610882487532388),(-6799241983428197,-5439393586742557),(0,2152720621883097)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨32006927326893056,[0, 9, 3, 1, 11, 4]⟩,(.cut 1 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨27891202937713408,[0, 9, 2, 1, 11, 4]⟩,.terminal⟩,⟨⟨12159463773321472,[9, 1, 11, 4, 0]⟩,.terminal⟩] (.branch (2,3) (.branch (2,0) (.branch (2,1) .done .done) .done) .done)

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (270,14580,4,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0270B013
