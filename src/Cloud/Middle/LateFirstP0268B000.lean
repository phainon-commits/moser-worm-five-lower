import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0268B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

def boxR00L : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

def boxR00RL : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-24477271140341506,-23117422743655867),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit

def boxR00RR : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

def boxR00RRL : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit

def boxR00RRR : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (1,0) (.branch (2,0) .done (.branch (0,3) .done .done)) .done)))

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 1 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 3 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (268,33,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,0)]

def boxR01L : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,0)]

def boxR01RL : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-23117422743655867),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,0)]

def boxR01RRL : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit

def boxR01RRR : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,0)]

def boxR01RRRL : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195)]

def boxR01RRRLL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195)]

def ruleR01RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLL : EfficientHigh.check ruleR01RRRLL boxR01RRRLL = true := by decide +kernel

theorem areaR01RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLL boxR01RRRLL).symm.trans geometryR01RRRLL) hit

def boxR01RRRLR : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195)]

def ruleR01RRRLR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLR : EfficientHigh.check ruleR01RRRLR boxR01RRRLR = true := by decide +kernel

theorem areaR01RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLR boxR01RRRLR).symm.trans geometryR01RRRLR) hit

theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRL 0 hit with left | right
  · exact areaR01RRRLL p w left
  · exact areaR01RRRLR p w right

def boxR01RRRR : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0)]

def boxR01RRRRL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0)]

def ruleR01RRRRL : FullHigh.Rule := .corner [⟨⟨22535277668220160,[9, 8, 1, 4, 12]⟩,.terminal⟩,⟨⟨44756304547417600,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨4766011822290176,[9, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR01RRRRL : EfficientHigh.check ruleR01RRRRL boxR01RRRRL = true := by decide +kernel

theorem areaR01RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRL boxR01RRRRL).symm.trans geometryR01RRRRL) hit

def boxR01RRRRR : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-21757574346970227,-16318180760227671),(-4305441243766195,0)]

def ruleR01RRRRR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRRR : EfficientHigh.check ruleR01RRRRR boxR01RRRRR = true := by decide +kernel

theorem areaR01RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRR boxR01RRRRR).symm.trans geometryR01RRRRR) hit

theorem areaR01RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRR 0 hit with left | right
  · exact areaR01RRRRL p w left
  · exact areaR01RRRRR p w right

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRR 8 hit with left | right
  · exact areaR01RRRL p w left
  · exact areaR01RRRR p w right

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 3 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (268,33,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

def boxR02L : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

def boxR02RL : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-23117422743655867),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

def boxR02RRL : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit

def boxR02RRR : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

def boxR02RRRL : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def boxR02RRRLL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def boxR02RRRLLL : Box := [(0,9432317002704587),(134410517288540364,137947636164554584),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def ruleR02RRRLLL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRLLL : EfficientHigh.check ruleR02RRRLLL boxR02RRRLLL = true := by decide +kernel

theorem areaR02RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLLL boxR02RRRLLL).symm.trans geometryR02RRRLLL) hit

def boxR02RRRLLR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def boxR02RRRLLRL : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-22437498545313047),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def ruleR02RRRLLRL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRLLRL : EfficientHigh.check ruleR02RRRLLRL boxR02RRRLLRL = true := by decide +kernel

theorem areaR02RRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLLRL boxR02RRRLLRL).symm.trans geometryR02RRRLLRL) hit

def boxR02RRRLLRR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def boxR02RRRLLRRL : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def boxR02RRRLLRRLL : Box := [(0,4716158501352293),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def ruleR02RRRLLRRLL : FullHigh.Rule := .corner [⟨⟨24061592905915136,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨17956330642278144,[3, 1, 6, 4, 7, 2]⟩,.terminal⟩,⟨⟨30039670489734656,[4, 12, 9, 8, 10, 1]⟩,.terminal⟩] .done

theorem geometryR02RRRLLRRLL : EfficientHigh.check ruleR02RRRLLRRLL boxR02RRRLLRRLL = true := by decide +kernel

theorem areaR02RRRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLLRRLL boxR02RRRLLRRLL).symm.trans geometryR02RRRLLRRLL) hit

def boxR02RRRLLRRLR : Box := [(4716158501352293,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def ruleR02RRRLLRRLR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRLLRRLR : EfficientHigh.check ruleR02RRRLLRRLR boxR02RRRLLRRLR = true := by decide +kernel

theorem areaR02RRRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLLRRLR boxR02RRRLLRRLR).symm.trans geometryR02RRRLLRRLR) hit

theorem areaR02RRRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRLLRRL 0 hit with left | right
  · exact areaR02RRRLLRRLL p w left
  · exact areaR02RRRLLRRLR p w right

def boxR02RRRLLRRR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def boxR02RRRLLRRRL : Box := [(0,4716158501352293),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def ruleR02RRRLLRRRL : FullHigh.Rule := .corner [⟨⟨49262486241345792,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨22795107796582144,[9, 1, 4, 12]⟩,.terminal⟩] .done

theorem geometryR02RRRLLRRRL : EfficientHigh.check ruleR02RRRLLRRRL boxR02RRRLLRRRL = true := by decide +kernel

theorem areaR02RRRLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLLRRRL boxR02RRRLLRRRL).symm.trans geometryR02RRRLLRRRL) hit

def boxR02RRRLLRRRR : Box := [(4716158501352293,9432317002704587),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def ruleR02RRRLLRRRR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRLLRRRR : EfficientHigh.check ruleR02RRRLLRRRR boxR02RRRLLRRRR = true := by decide +kernel

theorem areaR02RRRLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLLRRRR boxR02RRRLLRRRR).symm.trans geometryR02RRRLLRRRR) hit

theorem areaR02RRRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRLLRRR 0 hit with left | right
  · exact areaR02RRRLLRRRL p w left
  · exact areaR02RRRLLRRRR p w right

theorem areaR02RRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRLLRR 2 hit with left | right
  · exact areaR02RRRLLRRL p w left
  · exact areaR02RRRLLRRR p w right

theorem areaR02RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRLLR 3 hit with left | right
  · exact areaR02RRRLLRL p w left
  · exact areaR02RRRLLRR p w right

theorem areaR02RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRLL 1 hit with left | right
  · exact areaR02RRRLLL p w left
  · exact areaR02RRRLLR p w right

def boxR02RRRLR : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def ruleR02RRRLR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRLR : EfficientHigh.check ruleR02RRRLR boxR02RRRLR = true := by decide +kernel

theorem areaR02RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRLR boxR02RRRLR).symm.trans geometryR02RRRLR) hit

theorem areaR02RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRL 0 hit with left | right
  · exact areaR02RRRLL p w left
  · exact areaR02RRRLR p w right

def boxR02RRRR : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0)]

def boxR02RRRRL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0)]

def boxR02RRRRLL : Box := [(0,9432317002704587),(134410517288540364,137947636164554584),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0)]

def ruleR02RRRRLL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRRLL : EfficientHigh.check ruleR02RRRRLL boxR02RRRRLL = true := by decide +kernel

theorem areaR02RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRLL boxR02RRRRLL).symm.trans geometryR02RRRRLL) hit

def boxR02RRRRLR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0)]

def boxR02RRRRLRL : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-22437498545313047),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0)]

def ruleR02RRRRLRL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRRLRL : EfficientHigh.check ruleR02RRRRLRL boxR02RRRRLRL = true := by decide +kernel

theorem areaR02RRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRLRL boxR02RRRRLRL).symm.trans geometryR02RRRRLRL) hit

def boxR02RRRRLRR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0)]

def boxR02RRRRLRRL : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0)]

def boxR02RRRRLRRLL : Box := [(0,4716158501352293),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0)]

def ruleR02RRRRLRRLL : FullHigh.Rule := .corner [⟨⟨32713974531657984,[3, 1, 6, 4, 7, 2]⟩,.terminal⟩,⟨⟨7744302617656832,[9, 8, 1, 4, 12]⟩,.terminal⟩,⟨⟨31599316888613120,[9, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR02RRRRLRRLL : EfficientHigh.check ruleR02RRRRLRRLL boxR02RRRRLRRLL = true := by decide +kernel

theorem areaR02RRRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRLRRLL boxR02RRRRLRRLL).symm.trans geometryR02RRRRLRRLL) hit

def boxR02RRRRLRRLR : Box := [(4716158501352293,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0)]

def ruleR02RRRRLRRLR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRRLRRLR : EfficientHigh.check ruleR02RRRRLRRLR boxR02RRRRLRRLR = true := by decide +kernel

theorem areaR02RRRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRLRRLR boxR02RRRRLRRLR).symm.trans geometryR02RRRRLRRLR) hit

theorem areaR02RRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRRLRRL 0 hit with left | right
  · exact areaR02RRRRLRRLL p w left
  · exact areaR02RRRRLRRLR p w right

def boxR02RRRRLRRR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0)]

def boxR02RRRRLRRRL : Box := [(0,4716158501352293),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0)]

def ruleR02RRRRLRRRL : FullHigh.Rule := .corner [⟨⟨29286821028496896,[3, 1, 6, 4, 7, 2]⟩,.terminal⟩,⟨⟨8051742597841920,[8, 1, 11, 4, 7, 12]⟩,.terminal⟩,⟨⟨34719030411589120,[12, 9, 8, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR02RRRRLRRRL : EfficientHigh.check ruleR02RRRRLRRRL boxR02RRRRLRRRL = true := by decide +kernel

theorem areaR02RRRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRLRRRL boxR02RRRRLRRRL).symm.trans geometryR02RRRRLRRRL) hit

def boxR02RRRRLRRRR : Box := [(4716158501352293,9432317002704587),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0)]

def ruleR02RRRRLRRRR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRRLRRRR : EfficientHigh.check ruleR02RRRRLRRRR boxR02RRRRLRRRR = true := by decide +kernel

theorem areaR02RRRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRLRRRR boxR02RRRRLRRRR).symm.trans geometryR02RRRRLRRRR) hit

theorem areaR02RRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRRLRRR 0 hit with left | right
  · exact areaR02RRRRLRRRL p w left
  · exact areaR02RRRRLRRRR p w right

theorem areaR02RRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRRLRR 2 hit with left | right
  · exact areaR02RRRRLRRL p w left
  · exact areaR02RRRRLRRR p w right

theorem areaR02RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRRLR 3 hit with left | right
  · exact areaR02RRRRLRL p w left
  · exact areaR02RRRRLRR p w right

theorem areaR02RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRRL 1 hit with left | right
  · exact areaR02RRRRLL p w left
  · exact areaR02RRRRLR p w right

def boxR02RRRRR : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0)]

def ruleR02RRRRR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRRR : EfficientHigh.check ruleR02RRRRR boxR02RRRRR = true := by decide +kernel

theorem areaR02RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRR boxR02RRRRR).symm.trans geometryR02RRRRR) hit

theorem areaR02RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRR 0 hit with left | right
  · exact areaR02RRRRL p w left
  · exact areaR02RRRRR p w right

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRR 8 hit with left | right
  · exact areaR02RRRL p w left
  · exact areaR02RRRR p w right

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 1 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 3 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (268,33,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

def boxR03L : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit

def boxR03R : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

def boxR03RL : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-23117422743655867),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit

def boxR03RR : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

def boxR03RRL : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit

def boxR03RRR : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,0)]

def boxR03RRRL : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def boxR03RRRLL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def boxR03RRRLLL : Box := [(0,9432317002704587),(134410517288540364,137947636164554584),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def ruleR03RRRLLL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRLLL : EfficientHigh.check ruleR03RRRLLL boxR03RRRLLL = true := by decide +kernel

theorem areaR03RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLLL boxR03RRRLLL).symm.trans geometryR03RRRLLL) hit

def boxR03RRRLLR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def ruleR03RRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,0) .done (.branch (1,0) .done .done))

theorem geometryR03RRRLLR : EfficientHigh.check ruleR03RRRLLR boxR03RRRLLR = true := by decide +kernel

theorem areaR03RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLLR boxR03RRRLLR).symm.trans geometryR03RRRLLR) hit

theorem areaR03RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRLL 1 hit with left | right
  · exact areaR03RRRLLL p w left
  · exact areaR03RRRLLR p w right

def boxR03RRRLR : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195)]

def ruleR03RRRLR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03RRRLR : EfficientHigh.check ruleR03RRRLR boxR03RRRLR = true := by decide +kernel

theorem areaR03RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRLR boxR03RRRLR).symm.trans geometryR03RRRLR) hit

theorem areaR03RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRRL 0 hit with left | right
  · exact areaR03RRRLL p w left
  · exact areaR03RRRLR p w right

def boxR03RRRR : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-16318180760227671,-10878787173485114),(-4305441243766195,0)]

def ruleR03RRRR : FullHigh.Rule := .corner [⟨⟨54522317838584576,[12, 9, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨12008777875939072,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨5526498323404288,[9, 1, 6, 4, 12]⟩,.terminal⟩] (.branch (2,0) .done .done)

theorem geometryR03RRRR : EfficientHigh.check ruleR03RRRR boxR03RRRR = true := by decide +kernel

theorem areaR03RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRRR boxR03RRRR).symm.trans geometryR03RRRR) hit

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RRR 8 hit with left | right
  · exact areaR03RRRL p w left
  · exact areaR03RRRR p w right

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 1 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 3 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : stationaryView.lookup (268,33,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR04L : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit

def boxR04R : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR04RL : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-24477271140341506,-23117422743655867),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit

def boxR04RR : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR04RRL : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit

def boxR04RRR : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR04RRRL : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR04RRRLL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR04RRRLLL : Box := [(0,9432317002704587),(134410517288540364,137947636164554584),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR04RRRLLL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRLLL : EfficientHigh.check ruleR04RRRLLL boxR04RRRLLL = true := by decide +kernel

theorem areaR04RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLLL boxR04RRRLLL).symm.trans geometryR04RRRLLL) hit

def boxR04RRRLLR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR04RRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 8, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (0,1) (.branch (2,1) .done .done) .done))

theorem geometryR04RRRLLR : EfficientHigh.check ruleR04RRRLLR boxR04RRRLLR = true := by decide +kernel

theorem areaR04RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLLR boxR04RRRLLR).symm.trans geometryR04RRRLLR) hit

theorem areaR04RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRLL 1 hit with left | right
  · exact areaR04RRRLLL p w left
  · exact areaR04RRRLLR p w right

def boxR04RRRLR : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR04RRRLR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRLR : EfficientHigh.check ruleR04RRRLR boxR04RRRLR = true := by decide +kernel

theorem areaR04RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRLR boxR04RRRLR).symm.trans geometryR04RRRLR) hit

theorem areaR04RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRL 0 hit with left | right
  · exact areaR04RRRLL p w left
  · exact areaR04RRRLR p w right

def boxR04RRRR : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR04RRRRL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR04RRRRLL : Box := [(0,9432317002704587),(134410517288540364,137947636164554584),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR04RRRRLL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRRLL : EfficientHigh.check ruleR04RRRRLL boxR04RRRRLL = true := by decide +kernel

theorem areaR04RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRLL boxR04RRRRLL).symm.trans geometryR04RRRRLL) hit

def boxR04RRRRLR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR04RRRRLRL : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(0,14148475504056880),(-23117422743655867,-22437498545313047),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR04RRRRLRL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRRLRL : EfficientHigh.check ruleR04RRRRLRL boxR04RRRRLRL = true := by decide +kernel

theorem areaR04RRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRLRL boxR04RRRRLRL).symm.trans geometryR04RRRRLRL) hit

def boxR04RRRRLRR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(0,14148475504056880),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR04RRRRLRRL : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(0,7074237752028440),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR04RRRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 4, 7]⟩,(.cut 2 5 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done .done) .done)

theorem geometryR04RRRRLRRL : EfficientHigh.check ruleR04RRRRLRRL boxR04RRRRLRRL = true := by decide +kernel

theorem areaR04RRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRLRRL boxR04RRRRLRRL).symm.trans geometryR04RRRRLRRL) hit

def boxR04RRRRLRRR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR04RRRRLRRRL : Box := [(0,4716158501352293),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR04RRRRLRRRLL : Box := [(0,4716158501352293),(137947636164554584,139716195602561694),(7074237752028440,14148475504056880),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR04RRRRLRRRLL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRRLRRRLL : EfficientHigh.check ruleR04RRRRLRRRLL boxR04RRRRLRRRLL = true := by decide +kernel

theorem areaR04RRRRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRLRRRLL boxR04RRRRLRRRLL).symm.trans geometryR04RRRRLRRRLL) hit

def boxR04RRRRLRRRLR : Box := [(0,4716158501352293),(139716195602561694,141484755040568805),(7074237752028440,14148475504056880),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR04RRRRLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 2]⟩,.terminal⟩] .done

theorem geometryR04RRRRLRRRLR : EfficientHigh.check ruleR04RRRRLRRRLR boxR04RRRRLRRRLR = true := by decide +kernel

theorem areaR04RRRRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRLRRRLR boxR04RRRRLRRRLR).symm.trans geometryR04RRRRLRRRLR) hit

theorem areaR04RRRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRRLRRRL 1 hit with left | right
  · exact areaR04RRRRLRRRLL p w left
  · exact areaR04RRRRLRRRLR p w right

def boxR04RRRRLRRRR : Box := [(4716158501352293,9432317002704587),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR04RRRRLRRRR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRRLRRRR : EfficientHigh.check ruleR04RRRRLRRRR boxR04RRRRLRRRR = true := by decide +kernel

theorem areaR04RRRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRLRRRR boxR04RRRRLRRRR).symm.trans geometryR04RRRRLRRRR) hit

theorem areaR04RRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRRLRRR 0 hit with left | right
  · exact areaR04RRRRLRRRL p w left
  · exact areaR04RRRRLRRRR p w right

theorem areaR04RRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRRLRR 2 hit with left | right
  · exact areaR04RRRRLRRL p w left
  · exact areaR04RRRRLRRR p w right

theorem areaR04RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRRLR 3 hit with left | right
  · exact areaR04RRRRLRL p w left
  · exact areaR04RRRRLRR p w right

theorem areaR04RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRRL 1 hit with left | right
  · exact areaR04RRRRLL p w left
  · exact areaR04RRRRLR p w right

def boxR04RRRRR : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR04RRRRR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RRRRR : EfficientHigh.check ruleR04RRRRR boxR04RRRRR = true := by decide +kernel

theorem areaR04RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRRRR boxR04RRRRR).symm.trans geometryR04RRRRR) hit

theorem areaR04RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRRR 0 hit with left | right
  · exact areaR04RRRRL p w left
  · exact areaR04RRRRR p w right

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RRR 8 hit with left | right
  · exact areaR04RRRL p w left
  · exact areaR04RRRR p w right

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 1 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 3 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : stationaryView.lookup (268,33,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR05L : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit

def boxR05R : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR05RL : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-24477271140341506,-23117422743655867),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit

def boxR05RR : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR05RRL : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit

def boxR05RRR : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR05RRRL : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR05RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RRRL : EfficientHigh.check ruleR05RRRL boxR05RRRL = true := by decide +kernel

theorem areaR05RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRL boxR05RRRL).symm.trans geometryR05RRRL) hit

def boxR05RRRR : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR05RRRRL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR05RRRRLL : Box := [(0,9432317002704587),(134410517288540364,137947636164554584),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR05RRRRLL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RRRRLL : EfficientHigh.check ruleR05RRRRLL boxR05RRRRLL = true := by decide +kernel

theorem areaR05RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRLL boxR05RRRRLL).symm.trans geometryR05RRRRLL) hit

def boxR05RRRRLR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR05RRRRLRL : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(0,14148475504056880),(-23117422743655867,-22437498545313047),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR05RRRRLRL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RRRRLRL : EfficientHigh.check ruleR05RRRRLRL boxR05RRRRLRL = true := by decide +kernel

theorem areaR05RRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRLRL boxR05RRRRLRL).symm.trans geometryR05RRRRLRL) hit

def boxR05RRRRLRR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(0,14148475504056880),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR05RRRRLRRL : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(0,7074237752028440),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR05RRRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 10, 1, 6, 4, 12]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05RRRRLRRL : EfficientHigh.check ruleR05RRRRLRRL boxR05RRRRLRRL = true := by decide +kernel

theorem areaR05RRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRLRRL boxR05RRRRLRRL).symm.trans geometryR05RRRRLRRL) hit

def boxR05RRRRLRRR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR05RRRRLRRRL : Box := [(0,4716158501352293),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR05RRRRLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 2]⟩,.terminal⟩] .done

theorem geometryR05RRRRLRRRL : EfficientHigh.check ruleR05RRRRLRRRL boxR05RRRRLRRRL = true := by decide +kernel

theorem areaR05RRRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRLRRRL boxR05RRRRLRRRL).symm.trans geometryR05RRRRLRRRL) hit

def boxR05RRRRLRRRR : Box := [(4716158501352293,9432317002704587),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR05RRRRLRRRR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RRRRLRRRR : EfficientHigh.check ruleR05RRRRLRRRR boxR05RRRRLRRRR = true := by decide +kernel

theorem areaR05RRRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRLRRRR boxR05RRRRLRRRR).symm.trans geometryR05RRRRLRRRR) hit

theorem areaR05RRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRRLRRR 0 hit with left | right
  · exact areaR05RRRRLRRRL p w left
  · exact areaR05RRRRLRRRR p w right

theorem areaR05RRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRRLRR 2 hit with left | right
  · exact areaR05RRRRLRRL p w left
  · exact areaR05RRRRLRRR p w right

theorem areaR05RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRRLR 3 hit with left | right
  · exact areaR05RRRRLRL p w left
  · exact areaR05RRRRLRR p w right

theorem areaR05RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRRL 1 hit with left | right
  · exact areaR05RRRRLL p w left
  · exact areaR05RRRRLR p w right

def boxR05RRRRR : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR05RRRRR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR05RRRRR : EfficientHigh.check ruleR05RRRRR boxR05RRRRR = true := by decide +kernel

theorem areaR05RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRRRR boxR05RRRRR).symm.trans geometryR05RRRRR) hit

theorem areaR05RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRRR 0 hit with left | right
  · exact areaR05RRRRL p w left
  · exact areaR05RRRRR p w right

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RRR 8 hit with left | right
  · exact areaR05RRRL p w left
  · exact areaR05RRRR p w right

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 1 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 3 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : stationaryView.lookup (268,33,6,0) = some boxR05 := by native_decide

def boxR06 : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR06L : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit

def boxR06R : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR06RL : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-24477271140341506,-23117422743655867),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit

def boxR06RR : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR06RRL : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit

def boxR06RRR : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR06RRRL : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR06RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 10, 1, 4, 7]⟩,.terminal⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (1,0) .done .done)))

theorem geometryR06RRRL : EfficientHigh.check ruleR06RRRL boxR06RRRL = true := by decide +kernel

theorem areaR06RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRL boxR06RRRL).symm.trans geometryR06RRRL) hit

def boxR06RRRR : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR06RRRRL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR06RRRRLL : Box := [(0,9432317002704587),(134410517288540364,137947636164554584),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR06RRRRLL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRRLL : EfficientHigh.check ruleR06RRRRLL boxR06RRRRLL = true := by decide +kernel

theorem areaR06RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRLL boxR06RRRRLL).symm.trans geometryR06RRRRLL) hit

def boxR06RRRRLR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR06RRRRLRL : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(0,14148475504056880),(-23117422743655867,-22437498545313047),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR06RRRRLRL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRRLRL : EfficientHigh.check ruleR06RRRRLRL boxR06RRRRLRL = true := by decide +kernel

theorem areaR06RRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRLRL boxR06RRRRLRL).symm.trans geometryR06RRRRLRL) hit

def boxR06RRRRLRR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(0,14148475504056880),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR06RRRRLRRL : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(0,7074237752028440),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR06RRRRLRRLL : Box := [(0,4716158501352293),(137947636164554584,141484755040568805),(0,7074237752028440),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR06RRRRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 10, 1, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (2,1) .done .done) .done)

theorem geometryR06RRRRLRRLL : EfficientHigh.check ruleR06RRRRLRRLL boxR06RRRRLRRLL = true := by decide +kernel

theorem areaR06RRRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRLRRLL boxR06RRRRLRRLL).symm.trans geometryR06RRRRLRRLL) hit

def boxR06RRRRLRRLR : Box := [(4716158501352293,9432317002704587),(137947636164554584,141484755040568805),(0,7074237752028440),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR06RRRRLRRLR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRRLRRLR : EfficientHigh.check ruleR06RRRRLRRLR boxR06RRRRLRRLR = true := by decide +kernel

theorem areaR06RRRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRLRRLR boxR06RRRRLRRLR).symm.trans geometryR06RRRRLRRLR) hit

theorem areaR06RRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRLRRL 0 hit with left | right
  · exact areaR06RRRRLRRLL p w left
  · exact areaR06RRRRLRRLR p w right

def boxR06RRRRLRRR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR06RRRRLRRRL : Box := [(0,4716158501352293),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR06RRRRLRRRL : FullHigh.Rule := .corner [⟨⟨31483649719417088,[3, 1, 6, 4, 7, 2]⟩,.terminal⟩,⟨⟨40573944318510848,[2, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR06RRRRLRRRL : EfficientHigh.check ruleR06RRRRLRRRL boxR06RRRRLRRRL = true := by decide +kernel

theorem areaR06RRRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRLRRRL boxR06RRRRLRRRL).symm.trans geometryR06RRRRLRRRL) hit

def boxR06RRRRLRRRR : Box := [(4716158501352293,9432317002704587),(137947636164554584,141484755040568805),(7074237752028440,14148475504056880),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR06RRRRLRRRR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRRLRRRR : EfficientHigh.check ruleR06RRRRLRRRR boxR06RRRRLRRRR = true := by decide +kernel

theorem areaR06RRRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRLRRRR boxR06RRRRLRRRR).symm.trans geometryR06RRRRLRRRR) hit

theorem areaR06RRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRLRRR 0 hit with left | right
  · exact areaR06RRRRLRRRL p w left
  · exact areaR06RRRRLRRRR p w right

theorem areaR06RRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRLRR 2 hit with left | right
  · exact areaR06RRRRLRRL p w left
  · exact areaR06RRRRLRRR p w right

theorem areaR06RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRLR 3 hit with left | right
  · exact areaR06RRRRLRL p w left
  · exact areaR06RRRRLRR p w right

theorem areaR06RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRRL 1 hit with left | right
  · exact areaR06RRRRLL p w left
  · exact areaR06RRRRLR p w right

def boxR06RRRRR : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR06RRRRR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRRRR : EfficientHigh.check ruleR06RRRRR boxR06RRRRR = true := by decide +kernel

theorem areaR06RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRRRR boxR06RRRRR).symm.trans geometryR06RRRRR) hit

theorem areaR06RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRRR 0 hit with left | right
  · exact areaR06RRRRL p w left
  · exact areaR06RRRRR p w right

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RRR 8 hit with left | right
  · exact areaR06RRRL p w left
  · exact areaR06RRRR p w right

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 1 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 3 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : stationaryView.lookup (268,33,7,0) = some boxR06 := by native_decide

def boxR07 : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR07L : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit

def boxR07R : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR07RL : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-24477271140341506,-23117422743655867),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit

def boxR07RR : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR07RRL : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit

def boxR07RRR : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR07RRRL : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR07RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 10, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRL : EfficientHigh.check ruleR07RRRL boxR07RRRL = true := by decide +kernel

theorem areaR07RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRL boxR07RRRL).symm.trans geometryR07RRRL) hit

def boxR07RRRR : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR07RRRRL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR07RRRRLL : Box := [(0,9432317002704587),(134410517288540364,137947636164554584),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR07RRRRLL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRRLL : EfficientHigh.check ruleR07RRRRLL boxR07RRRRLL = true := by decide +kernel

theorem areaR07RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRRLL boxR07RRRRLL).symm.trans geometryR07RRRRLL) hit

def boxR07RRRRLR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR07RRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 8, 1, 6, 4, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRRLR : EfficientHigh.check ruleR07RRRRLR boxR07RRRRLR = true := by decide +kernel

theorem areaR07RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRRLR boxR07RRRRLR).symm.trans geometryR07RRRRLR) hit

theorem areaR07RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRRRL 1 hit with left | right
  · exact areaR07RRRRLL p w left
  · exact areaR07RRRRLR p w right

def boxR07RRRRR : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(0,14148475504056880),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR07RRRRR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RRRRR : EfficientHigh.check ruleR07RRRRR boxR07RRRRR = true := by decide +kernel

theorem areaR07RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRRRR boxR07RRRRR).symm.trans geometryR07RRRRR) hit

theorem areaR07RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRRR 0 hit with left | right
  · exact areaR07RRRRL p w left
  · exact areaR07RRRRR p w right

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RRR 8 hit with left | right
  · exact areaR07RRRL p w left
  · exact areaR07RRRR p w right

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 1 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : stationaryView.lookup (268,33,8,0) = some boxR07 := by native_decide

def boxR08 : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR08L : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit

def boxR08R : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR08RL : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-23117422743655867),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit

def boxR08RR : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR08RRL : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit

def boxR08RRR : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR08RRRL : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR08RRRLL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR08RRRLLL : Box := [(0,9432317002704587),(134410517288540364,137947636164554584),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR08RRRLLL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRLLL : EfficientHigh.check ruleR08RRRLLL boxR08RRRLLL = true := by decide +kernel

theorem areaR08RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLLL boxR08RRRLLL).symm.trans geometryR08RRRLLL) hit

def boxR08RRRLLR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR08RRRLLRL : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-22437498545313047),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR08RRRLLRL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRLLRL : EfficientHigh.check ruleR08RRRLLRL boxR08RRRLLRL = true := by decide +kernel

theorem areaR08RRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLLRL boxR08RRRLLRL).symm.trans geometryR08RRRLLRL) hit

def boxR08RRRLLRR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR08RRRLLRRL : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR08RRRLLRRLL : Box := [(0,4716158501352293),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR08RRRLLRRLLL : Box := [(0,4716158501352293),(137947636164554584,139716195602561694),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR08RRRLLRRLLL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRLLRRLLL : EfficientHigh.check ruleR08RRRLLRRLLL boxR08RRRLLRRLLL = true := by decide +kernel

theorem areaR08RRRLLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLLRRLLL boxR08RRRLLRRLLL).symm.trans geometryR08RRRLLRRLLL) hit

def boxR08RRRLLRRLLR : Box := [(0,4716158501352293),(139716195602561694,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR08RRRLLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 2]⟩,.terminal⟩] .done

theorem geometryR08RRRLLRRLLR : EfficientHigh.check ruleR08RRRLLRRLLR boxR08RRRLLRRLLR = true := by decide +kernel

theorem areaR08RRRLLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLLRRLLR boxR08RRRLLRRLLR).symm.trans geometryR08RRRLLRRLLR) hit

theorem areaR08RRRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRLLRRLL 1 hit with left | right
  · exact areaR08RRRLLRRLLL p w left
  · exact areaR08RRRLLRRLLR p w right

def boxR08RRRLLRRLR : Box := [(4716158501352293,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR08RRRLLRRLR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRLLRRLR : EfficientHigh.check ruleR08RRRLLRRLR boxR08RRRLLRRLR = true := by decide +kernel

theorem areaR08RRRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLLRRLR boxR08RRRLLRRLR).symm.trans geometryR08RRRLLRRLR) hit

theorem areaR08RRRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRLLRRL 0 hit with left | right
  · exact areaR08RRRLLRRLL p w left
  · exact areaR08RRRLLRRLR p w right

def boxR08RRRLLRRR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR08RRRLLRRRL : Box := [(0,4716158501352293),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR08RRRLLRRRL : FullHigh.Rule := .corner [⟨⟨23614118289634560,[2, 9, 1, 4, 7]⟩,.terminal⟩,⟨⟨48443475748293376,[2, 3, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR08RRRLLRRRL : EfficientHigh.check ruleR08RRRLLRRRL boxR08RRRLLRRRL = true := by decide +kernel

theorem areaR08RRRLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLLRRRL boxR08RRRLLRRRL).symm.trans geometryR08RRRLLRRRL) hit

def boxR08RRRLLRRRR : Box := [(4716158501352293,9432317002704587),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR08RRRLLRRRR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRLLRRRR : EfficientHigh.check ruleR08RRRLLRRRR boxR08RRRLLRRRR = true := by decide +kernel

theorem areaR08RRRLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLLRRRR boxR08RRRLLRRRR).symm.trans geometryR08RRRLLRRRR) hit

theorem areaR08RRRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRLLRRR 0 hit with left | right
  · exact areaR08RRRLLRRRL p w left
  · exact areaR08RRRLLRRRR p w right

theorem areaR08RRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRLLRR 2 hit with left | right
  · exact areaR08RRRLLRRL p w left
  · exact areaR08RRRLLRRR p w right

theorem areaR08RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRLLR 3 hit with left | right
  · exact areaR08RRRLLRL p w left
  · exact areaR08RRRLLRR p w right

theorem areaR08RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRLL 1 hit with left | right
  · exact areaR08RRRLLL p w left
  · exact areaR08RRRLLR p w right

def boxR08RRRLR : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR08RRRLR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRLR : EfficientHigh.check ruleR08RRRLR boxR08RRRLR = true := by decide +kernel

theorem areaR08RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRLR boxR08RRRLR).symm.trans geometryR08RRRLR) hit

theorem areaR08RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRL 0 hit with left | right
  · exact areaR08RRRLL p w left
  · exact areaR08RRRLR p w right

def boxR08RRRR : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR08RRRRL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR08RRRRLL : Box := [(0,9432317002704587),(134410517288540364,137947636164554584),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR08RRRRLL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRRLL : EfficientHigh.check ruleR08RRRRLL boxR08RRRRLL = true := by decide +kernel

theorem areaR08RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRLL boxR08RRRRLL).symm.trans geometryR08RRRRLL) hit

def boxR08RRRRLR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR08RRRRLRL : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-22437498545313047),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR08RRRRLRL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRRLRL : EfficientHigh.check ruleR08RRRRLRL boxR08RRRRLRL = true := by decide +kernel

theorem areaR08RRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRLRL boxR08RRRRLRL).symm.trans geometryR08RRRRLRL) hit

def boxR08RRRRLRR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR08RRRRLRRL : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR08RRRRLRRLL : Box := [(0,4716158501352293),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR08RRRRLRRLLL : Box := [(0,4716158501352293),(137947636164554584,139716195602561694),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR08RRRRLRRLLL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRRLRRLLL : EfficientHigh.check ruleR08RRRRLRRLLL boxR08RRRRLRRLLL = true := by decide +kernel

theorem areaR08RRRRLRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRLRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRLRRLLL boxR08RRRRLRRLLL).symm.trans geometryR08RRRRLRRLLL) hit

def boxR08RRRRLRRLLR : Box := [(0,4716158501352293),(139716195602561694,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR08RRRRLRRLLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 2]⟩,.terminal⟩] .done

theorem geometryR08RRRRLRRLLR : EfficientHigh.check ruleR08RRRRLRRLLR boxR08RRRRLRRLLR = true := by decide +kernel

theorem areaR08RRRRLRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRLRRLLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRLRRLLR boxR08RRRRLRRLLR).symm.trans geometryR08RRRRLRRLLR) hit

theorem areaR08RRRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRLRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRLRRLL 1 hit with left | right
  · exact areaR08RRRRLRRLLL p w left
  · exact areaR08RRRRLRRLLR p w right

def boxR08RRRRLRRLR : Box := [(4716158501352293,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR08RRRRLRRLR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRRLRRLR : EfficientHigh.check ruleR08RRRRLRRLR boxR08RRRRLRRLR = true := by decide +kernel

theorem areaR08RRRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRLRRLR boxR08RRRRLRRLR).symm.trans geometryR08RRRRLRRLR) hit

theorem areaR08RRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRLRRL 0 hit with left | right
  · exact areaR08RRRRLRRLL p w left
  · exact areaR08RRRRLRRLR p w right

def boxR08RRRRLRRR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR08RRRRLRRRL : Box := [(0,4716158501352293),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR08RRRRLRRRLL : Box := [(0,4716158501352293),(137947636164554584,139716195602561694),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR08RRRRLRRRLL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRRLRRRLL : EfficientHigh.check ruleR08RRRRLRRRLL boxR08RRRRLRRRLL = true := by decide +kernel

theorem areaR08RRRRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRLRRRLL boxR08RRRRLRRRLL).symm.trans geometryR08RRRRLRRRLL) hit

def boxR08RRRRLRRRLR : Box := [(0,4716158501352293),(139716195602561694,141484755040568805),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR08RRRRLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 2]⟩,.terminal⟩] .done

theorem geometryR08RRRRLRRRLR : EfficientHigh.check ruleR08RRRRLRRRLR boxR08RRRRLRRRLR = true := by decide +kernel

theorem areaR08RRRRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRLRRRLR boxR08RRRRLRRRLR).symm.trans geometryR08RRRRLRRRLR) hit

theorem areaR08RRRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRLRRRL 1 hit with left | right
  · exact areaR08RRRRLRRRLL p w left
  · exact areaR08RRRRLRRRLR p w right

def boxR08RRRRLRRRR : Box := [(4716158501352293,9432317002704587),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR08RRRRLRRRR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRRLRRRR : EfficientHigh.check ruleR08RRRRLRRRR boxR08RRRRLRRRR = true := by decide +kernel

theorem areaR08RRRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRLRRRR boxR08RRRRLRRRR).symm.trans geometryR08RRRRLRRRR) hit

theorem areaR08RRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRLRRR 0 hit with left | right
  · exact areaR08RRRRLRRRL p w left
  · exact areaR08RRRRLRRRR p w right

theorem areaR08RRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRLRR 2 hit with left | right
  · exact areaR08RRRRLRRL p w left
  · exact areaR08RRRRLRRR p w right

theorem areaR08RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRLR 3 hit with left | right
  · exact areaR08RRRRLRL p w left
  · exact areaR08RRRRLRR p w right

theorem areaR08RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRRL 1 hit with left | right
  · exact areaR08RRRRLL p w left
  · exact areaR08RRRRLR p w right

def boxR08RRRRR : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR08RRRRR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RRRRR : EfficientHigh.check ruleR08RRRRR boxR08RRRRR = true := by decide +kernel

theorem areaR08RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRRRR boxR08RRRRR).symm.trans geometryR08RRRRR) hit

theorem areaR08RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRRR 0 hit with left | right
  · exact areaR08RRRRL p w left
  · exact areaR08RRRRR p w right

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RRR 8 hit with left | right
  · exact areaR08RRRL p w left
  · exact areaR08RRRR p w right

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : stationaryView.lookup (268,33,9,0) = some boxR08 := by native_decide

def boxR09 : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR09L : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit

def boxR09R : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR09RL : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-23117422743655867),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit

def boxR09RR : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR09RRL : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit

def boxR09RRR : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR09RRRL : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR09RRRLL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR09RRRLLL : Box := [(0,9432317002704587),(134410517288540364,137947636164554584),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR09RRRLLL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRLLL : EfficientHigh.check ruleR09RRRLLL boxR09RRRLLL = true := by decide +kernel

theorem areaR09RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLLL boxR09RRRLLL).symm.trans geometryR09RRRLLL) hit

def boxR09RRRLLR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR09RRRLLRL : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-22437498545313047),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR09RRRLLRL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRLLRL : EfficientHigh.check ruleR09RRRLLRL boxR09RRRLLRL = true := by decide +kernel

theorem areaR09RRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLLRL boxR09RRRLLRL).symm.trans geometryR09RRRLLRL) hit

def boxR09RRRLLRR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR09RRRLLRRL : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR09RRRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 8, 10, 1, 6, 4, 0]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRLLRRL : EfficientHigh.check ruleR09RRRLLRRL boxR09RRRLLRRL = true := by decide +kernel

theorem areaR09RRRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLLRRL boxR09RRRLLRRL).symm.trans geometryR09RRRLLRRL) hit

def boxR09RRRLLRRR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR09RRRLLRRRL : Box := [(0,4716158501352293),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR09RRRLLRRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 2]⟩,.terminal⟩] .done

theorem geometryR09RRRLLRRRL : EfficientHigh.check ruleR09RRRLLRRRL boxR09RRRLLRRRL = true := by decide +kernel

theorem areaR09RRRLLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLLRRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLLRRRL boxR09RRRLLRRRL).symm.trans geometryR09RRRLLRRRL) hit

def boxR09RRRLLRRRR : Box := [(4716158501352293,9432317002704587),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR09RRRLLRRRR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRLLRRRR : EfficientHigh.check ruleR09RRRLLRRRR boxR09RRRLLRRRR = true := by decide +kernel

theorem areaR09RRRLLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLLRRRR boxR09RRRLLRRRR).symm.trans geometryR09RRRLLRRRR) hit

theorem areaR09RRRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRLLRRR 0 hit with left | right
  · exact areaR09RRRLLRRRL p w left
  · exact areaR09RRRLLRRRR p w right

theorem areaR09RRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRLLRR 2 hit with left | right
  · exact areaR09RRRLLRRL p w left
  · exact areaR09RRRLLRRR p w right

theorem areaR09RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRLLR 3 hit with left | right
  · exact areaR09RRRLLRL p w left
  · exact areaR09RRRLLRR p w right

theorem areaR09RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRLL 1 hit with left | right
  · exact areaR09RRRLLL p w left
  · exact areaR09RRRLLR p w right

def boxR09RRRLR : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR09RRRLR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRLR : EfficientHigh.check ruleR09RRRLR boxR09RRRLR = true := by decide +kernel

theorem areaR09RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRLR boxR09RRRLR).symm.trans geometryR09RRRLR) hit

theorem areaR09RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRL 0 hit with left | right
  · exact areaR09RRRLL p w left
  · exact areaR09RRRLR p w right

def boxR09RRRR : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR09RRRRL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def boxR09RRRRLL : Box := [(0,9432317002704587),(134410517288540364,137947636164554584),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR09RRRRLL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRRLL : EfficientHigh.check ruleR09RRRRLL boxR09RRRRLL = true := by decide +kernel

theorem areaR09RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRLL boxR09RRRRLL).symm.trans geometryR09RRRRLL) hit

def boxR09RRRRLR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR09RRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 8, 1, 6, 4, 0]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,1) (.branch (1,1) .done (.branch (2,3) (.branch (1,3) .done .done) .done)) .done) .done)

theorem geometryR09RRRRLR : EfficientHigh.check ruleR09RRRRLR boxR09RRRRLR = true := by decide +kernel

theorem areaR09RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRLR boxR09RRRRLR).symm.trans geometryR09RRRRLR) hit

theorem areaR09RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRRL 1 hit with left | right
  · exact areaR09RRRRLL p w left
  · exact areaR09RRRRLR p w right

def boxR09RRRRR : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-10878787173485114,-5439393586742557),(-4305441243766195,0)]

def ruleR09RRRRR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09RRRRR : EfficientHigh.check ruleR09RRRRR boxR09RRRRR = true := by decide +kernel

theorem areaR09RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRRRR boxR09RRRRR).symm.trans geometryR09RRRRR) hit

theorem areaR09RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRRR 0 hit with left | right
  · exact areaR09RRRRL p w left
  · exact areaR09RRRRR p w right

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RRR 8 hit with left | right
  · exact areaR09RRRL p w left
  · exact areaR09RRRR p w right

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 1 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : stationaryView.lookup (268,33,10,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR10L : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR10RL : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-23117422743655867),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR10RRL : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit

def boxR10RRR : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR10RRRL : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR10RRRLL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR10RRRLLL : Box := [(0,9432317002704587),(134410517288540364,137947636164554584),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR10RRRLLL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRLLL : EfficientHigh.check ruleR10RRRLLL boxR10RRRLLL = true := by decide +kernel

theorem areaR10RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLLL boxR10RRRLLL).symm.trans geometryR10RRRLLL) hit

def boxR10RRRLLR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR10RRRLLRL : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-22437498545313047),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR10RRRLLRL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRLLRL : EfficientHigh.check ruleR10RRRLLRL boxR10RRRLLRL = true := by decide +kernel

theorem areaR10RRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLLRL boxR10RRRLLRL).symm.trans geometryR10RRRLLRL) hit

def boxR10RRRLLRR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR10RRRLLRRL : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR10RRRLLRRLL : Box := [(0,4716158501352293),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR10RRRLLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 4, 7]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (1,0) .done (.branch (2,0) (.branch (1,1) .done .done) .done)) .done))

theorem geometryR10RRRLLRRLL : EfficientHigh.check ruleR10RRRLLRRLL boxR10RRRLLRRLL = true := by decide +kernel

theorem areaR10RRRLLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLLRRLL boxR10RRRLLRRLL).symm.trans geometryR10RRRLLRRLL) hit

def boxR10RRRLLRRLR : Box := [(4716158501352293,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR10RRRLLRRLR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRLLRRLR : EfficientHigh.check ruleR10RRRLLRRLR boxR10RRRLLRRLR = true := by decide +kernel

theorem areaR10RRRLLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLLRRLR boxR10RRRLLRRLR).symm.trans geometryR10RRRLLRRLR) hit

theorem areaR10RRRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRLLRRL 0 hit with left | right
  · exact areaR10RRRLLRRLL p w left
  · exact areaR10RRRLLRRLR p w right

def boxR10RRRLLRRR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR10RRRLLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,0) .done .done))

theorem geometryR10RRRLLRRR : EfficientHigh.check ruleR10RRRLLRRR boxR10RRRLLRRR = true := by decide +kernel

theorem areaR10RRRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLLRRR boxR10RRRLLRRR).symm.trans geometryR10RRRLLRRR) hit

theorem areaR10RRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRLLRR 2 hit with left | right
  · exact areaR10RRRLLRRL p w left
  · exact areaR10RRRLLRRR p w right

theorem areaR10RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRLLR 3 hit with left | right
  · exact areaR10RRRLLRL p w left
  · exact areaR10RRRLLRR p w right

theorem areaR10RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRLL 1 hit with left | right
  · exact areaR10RRRLLL p w left
  · exact areaR10RRRLLR p w right

def boxR10RRRLR : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR10RRRLR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRLR : EfficientHigh.check ruleR10RRRLR boxR10RRRLR = true := by decide +kernel

theorem areaR10RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRLR boxR10RRRLR).symm.trans geometryR10RRRLR) hit

theorem areaR10RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRL 0 hit with left | right
  · exact areaR10RRRLL p w left
  · exact areaR10RRRLR p w right

def boxR10RRRR : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10RRRRL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10RRRRLL : Box := [(0,9432317002704587),(134410517288540364,137947636164554584),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR10RRRRLL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRRLL : EfficientHigh.check ruleR10RRRRLL boxR10RRRRLL = true := by decide +kernel

theorem areaR10RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRRLL boxR10RRRRLL).symm.trans geometryR10RRRRLL) hit

def boxR10RRRRLR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10RRRRLRL : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-22437498545313047),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR10RRRRLRL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRRLRL : EfficientHigh.check ruleR10RRRRLRL boxR10RRRRLRL = true := by decide +kernel

theorem areaR10RRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRRLRL boxR10RRRRLRL).symm.trans geometryR10RRRRLRL) hit

def boxR10RRRRLRR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10RRRRLRRL : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10RRRRLRRLL : Box := [(0,4716158501352293),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR10RRRRLRRLL : FullHigh.Rule := .corner [⟨⟨31483649719417088,[3, 1, 6, 4, 7, 2]⟩,.terminal⟩,⟨⟨40573944318510848,[2, 8, 1, 4, 7]⟩,.terminal⟩] .done

theorem geometryR10RRRRLRRLL : EfficientHigh.check ruleR10RRRRLRRLL boxR10RRRRLRRLL = true := by decide +kernel

theorem areaR10RRRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRRLRRLL boxR10RRRRLRRLL).symm.trans geometryR10RRRRLRRLL) hit

def boxR10RRRRLRRLR : Box := [(4716158501352293,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR10RRRRLRRLR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRRLRRLR : EfficientHigh.check ruleR10RRRRLRRLR boxR10RRRRLRRLR = true := by decide +kernel

theorem areaR10RRRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRRLRRLR boxR10RRRRLRRLR).symm.trans geometryR10RRRRLRRLR) hit

theorem areaR10RRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRRLRRL 0 hit with left | right
  · exact areaR10RRRRLRRLL p w left
  · exact areaR10RRRRLRRLR p w right

def boxR10RRRRLRRR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10RRRRLRRRL : Box := [(0,4716158501352293),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR10RRRRLRRRLL : Box := [(0,4716158501352293),(137947636164554584,139716195602561694),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR10RRRRLRRRLL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRRLRRRLL : EfficientHigh.check ruleR10RRRRLRRRLL boxR10RRRRLRRRLL = true := by decide +kernel

theorem areaR10RRRRLRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRLRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRRLRRRLL boxR10RRRRLRRRLL).symm.trans geometryR10RRRRLRRRLL) hit

def boxR10RRRRLRRRLR : Box := [(0,4716158501352293),(139716195602561694,141484755040568805),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR10RRRRLRRRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 8, 1, 11, 4, 7]⟩,(.cut 3 6 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRRLRRRLR : EfficientHigh.check ruleR10RRRRLRRRLR boxR10RRRRLRRRLR = true := by decide +kernel

theorem areaR10RRRRLRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRLRRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRRLRRRLR boxR10RRRRLRRRLR).symm.trans geometryR10RRRRLRRRLR) hit

theorem areaR10RRRRLRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRLRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRRLRRRL 1 hit with left | right
  · exact areaR10RRRRLRRRLL p w left
  · exact areaR10RRRRLRRRLR p w right

def boxR10RRRRLRRRR : Box := [(4716158501352293,9432317002704587),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR10RRRRLRRRR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRRLRRRR : EfficientHigh.check ruleR10RRRRLRRRR boxR10RRRRLRRRR = true := by decide +kernel

theorem areaR10RRRRLRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRLRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRRLRRRR boxR10RRRRLRRRR).symm.trans geometryR10RRRRLRRRR) hit

theorem areaR10RRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRLRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRRLRRR 0 hit with left | right
  · exact areaR10RRRRLRRRL p w left
  · exact areaR10RRRRLRRRR p w right

theorem areaR10RRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRRLRR 2 hit with left | right
  · exact areaR10RRRRLRRL p w left
  · exact areaR10RRRRLRRR p w right

theorem areaR10RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRRLR 3 hit with left | right
  · exact areaR10RRRRLRL p w left
  · exact areaR10RRRRLRR p w right

theorem areaR10RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRRL 1 hit with left | right
  · exact areaR10RRRRLL p w left
  · exact areaR10RRRRLR p w right

def boxR10RRRRR : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-21757574346970227,-16318180760227671),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR10RRRRR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRRR : EfficientHigh.check ruleR10RRRRR boxR10RRRRR = true := by decide +kernel

theorem areaR10RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRRR boxR10RRRRR).symm.trans geometryR10RRRRR) hit

theorem areaR10RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRRR 0 hit with left | right
  · exact areaR10RRRRL p w left
  · exact areaR10RRRRR p w right

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRR 8 hit with left | right
  · exact areaR10RRRL p w left
  · exact areaR10RRRR p w right

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 1 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (268,33,11,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-27196967933712784,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11L : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-27196967933712784,-24477271140341506),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit

def boxR11R : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11RL : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-24477271140341506,-23117422743655867),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit

def boxR11RR : Box := [(0,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11RRL : Box := [(0,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit

def boxR11RRR : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,0)]

def boxR11RRRL : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR11RRRLL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR11RRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 10, 1, 4, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,1) (.branch (2,0) .done .done) .done))

theorem geometryR11RRRLL : EfficientHigh.check ruleR11RRRLL boxR11RRRLL = true := by decide +kernel

theorem areaR11RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRLL boxR11RRRLL).symm.trans geometryR11RRRLL) hit

def boxR11RRRLR : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR11RRRLR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RRRLR : EfficientHigh.check ruleR11RRRLR boxR11RRRLR = true := by decide +kernel

theorem areaR11RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRLR boxR11RRRLR).symm.trans geometryR11RRRLR) hit

theorem areaR11RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRRL 0 hit with left | right
  · exact areaR11RRRLL p w left
  · exact areaR11RRRLR p w right

def boxR11RRRR : Box := [(0,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11RRRRL : Box := [(0,9432317002704587),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11RRRRLL : Box := [(0,9432317002704587),(134410517288540364,137947636164554584),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR11RRRRLL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RRRRLL : EfficientHigh.check ruleR11RRRRLL boxR11RRRRLL = true := by decide +kernel

theorem areaR11RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRRLL boxR11RRRRLL).symm.trans geometryR11RRRRLL) hit

def boxR11RRRRLR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11RRRRLRL : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-22437498545313047),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR11RRRRLRL : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RRRRLRL : EfficientHigh.check ruleR11RRRRLRL boxR11RRRRLRL = true := by decide +kernel

theorem areaR11RRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRRLRL boxR11RRRRLRL).symm.trans geometryR11RRRRLRL) hit

def boxR11RRRRLRR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11RRRRLRRL : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR11RRRRLRRLL : Box := [(0,4716158501352293),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR11RRRRLRRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[8, 1, 6, 4, 7, 2]⟩,.terminal⟩] .done

theorem geometryR11RRRRLRRLL : EfficientHigh.check ruleR11RRRRLRRLL boxR11RRRRLRRLL = true := by decide +kernel

theorem areaR11RRRRLRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRRLRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRRLRRLL boxR11RRRRLRRLL).symm.trans geometryR11RRRRLRRLL) hit

def boxR11RRRRLRRLR : Box := [(4716158501352293,9432317002704587),(137947636164554584,141484755040568805),(14148475504056880,21222713256085320),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR11RRRRLRRLR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RRRRLRRLR : EfficientHigh.check ruleR11RRRRLRRLR boxR11RRRRLRRLR = true := by decide +kernel

theorem areaR11RRRRLRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRRLRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRRLRRLR boxR11RRRRLRRLR).symm.trans geometryR11RRRRLRRLR) hit

theorem areaR11RRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRRLRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRRRLRRL 0 hit with left | right
  · exact areaR11RRRRLRRLL p w left
  · exact areaR11RRRRLRRLR p w right

def boxR11RRRRLRRR : Box := [(0,9432317002704587),(137947636164554584,141484755040568805),(21222713256085320,28296951008113761),(-22437498545313047,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR11RRRRLRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[2, 9, 1, 11, 4, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (0,1) (.branch (2,0) (.branch (2,1) .done .done) .done) .done) .done)

theorem geometryR11RRRRLRRR : EfficientHigh.check ruleR11RRRRLRRR boxR11RRRRLRRR = true := by decide +kernel

theorem areaR11RRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRRLRRR boxR11RRRRLRRR).symm.trans geometryR11RRRRLRRR) hit

theorem areaR11RRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRRRLRR 2 hit with left | right
  · exact areaR11RRRRLRRL p w left
  · exact areaR11RRRRLRRR p w right

theorem areaR11RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRRRLR 3 hit with left | right
  · exact areaR11RRRRLRL p w left
  · exact areaR11RRRRLRR p w right

theorem areaR11RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRRRL 1 hit with left | right
  · exact areaR11RRRRLL p w left
  · exact areaR11RRRRLR p w right

def boxR11RRRRR : Box := [(9432317002704587,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-23117422743655867,-21757574346970227),(0,4305441243766194),(-16318180760227671,-10878787173485114),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR11RRRRR : FullHigh.Rule := .corner [⟨⟨43850131823691520,[5, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨20123494765158400,[8, 1, 6, 4, 7, 2]⟩,(.cut 1 4 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3447185916712704,[2, 3, 1, 4, 7]⟩,.terminal⟩,⟨⟨3353847253878272,[0, 2, 8, 5, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩,⟨⟨1282934278487040,[7, 2, 3, 1, 6, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RRRRR : EfficientHigh.check ruleR11RRRRR boxR11RRRRR = true := by decide +kernel

theorem areaR11RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRRRR boxR11RRRRR).symm.trans geometryR11RRRRR) hit

theorem areaR11RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRRR 0 hit with left | right
  · exact areaR11RRRRL p w left
  · exact areaR11RRRRR p w right

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RRR 8 hit with left | right
  · exact areaR11RRRL p w left
  · exact areaR11RRRR p w right

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 1 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (268,33,12,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(12379916066049770,14148475504056880),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195)]

def boxR12L : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(12379916066049770,13264195785053325),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit

def boxR12R : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(13264195785053325,14148475504056880),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4843621399236970,-4305441243766195)]

def boxR12RL : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(13264195785053325,14148475504056880),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4843621399236970,-4574531321501583)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit

def boxR12RR : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(13264195785053325,14148475504056880),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4574531321501583,-4305441243766195)]

def boxR12RRL : Box := [(0,1179039625338073),(120262041784483484,127336279536511924),(13264195785053325,14148475504056880),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4574531321501583,-4305441243766195)]

def boxR12RRLL : Box := [(0,1179039625338073),(120262041784483484,127336279536511924),(13264195785053325,14148475504056880),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-13598483966856393),(0,2152720621883097),(-10878787173485114,-8159090380113836),(-4574531321501583,-4305441243766195)]

def ruleR12RRLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 10, 1, 4, 7, 0, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR12RRLL : EfficientHigh.check ruleR12RRLL boxR12RRLL = true := by decide +kernel

theorem areaR12RRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLL boxR12RRLL).symm.trans geometryR12RRLL) hit

def boxR12RRLR : Box := [(0,1179039625338073),(120262041784483484,127336279536511924),(13264195785053325,14148475504056880),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-13598483966856393),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(-4574531321501583,-4305441243766195)]

def ruleR12RRLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 3, 10, 1, 6, 4, 7, 0, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR12RRLR : EfficientHigh.check ruleR12RRLR boxR12RRLR = true := by decide +kernel

theorem areaR12RRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRLR boxR12RRLR).symm.trans geometryR12RRLR) hit

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RRL 6 hit with left | right
  · exact areaR12RRLL p w left
  · exact areaR12RRLR p w right

def boxR12RRR : Box := [(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(13264195785053325,14148475504056880),(-21757574346970227,-19037877553598949),(0,2152720621883097),(-16318180760227671,-13598483966856393),(0,4305441243766194),(-10878787173485114,-8159090380113836),(-4574531321501583,-4305441243766195)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 10, 1]⟩,(.cut 1 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 0 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 8 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : tailAdaptiveView.lookup (268,327,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(9727076909039105,10611356628042660),(-16318180760227671,-13598483966856393),(3767261088295419,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,7789827276298802),(-2719696793371279,0),(-1614540466412324,-1076360310941549)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 6, 4, 7]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (268,622,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10771734808902666),(-10878787173485114,-5439393586742557),(-1906055227700284,0)]

def boxR14L : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10771734808902666),(-10878787173485114,-8159090380113836),(-1906055227700284,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit

def boxR14R : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(8072702332061613,8610882487532388),(-16318180760227671,-13598483966856393),(8610882487532388,10771734808902666),(-8159090380113836,-5439393586742557),(-1906055227700284,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR14 7 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : stationaryView.lookup (268,929,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,17685594380071100),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(7534522176590839,8072702332061613),(-13598483966856393,-10878787173485114),(6881678212879391,8610882487532388),(-5439393586742557,0),(-2352209188673340,0)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 1, 6, 4]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (268,992,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0268B000
