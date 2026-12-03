import Dec03.DirectRoute
import Coverage.Historical.Snapshots.stationaryView
import Coverage.Historical.Snapshots.tailAdaptiveView

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.LateFirstP0768B000
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(14148475504056880,18864634005409174),(367860363105478894,374934600857507334),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def boxR00L : Box := [(14148475504056880,18864634005409174),(367860363105478894,371397481981493114),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 8, 4, 5, 12]⟩,(.cut 3 7 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit

def boxR00R : Box := [(14148475504056880,18864634005409174),(371397481981493114,374934600857507334),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-21757574346970227,-10878787173485114),(-8610882487532389,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨10826322805122560,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨28232235256844800,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12320717807863552,[6, 1, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17756874368319744,[4, 0, 2, 6, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2921443799777280,[4, 5, 0, 6, 3, 1]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : stationaryView.lookup (768,61,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,18864634005409174),(367860363105478894,374934600857507334),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR01L : Box := [(0,9432317002704587),(367860363105478894,374934600857507334),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨10826322805122560,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨28232235256844800,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12320717807863552,[6, 1, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17756874368319744,[4, 0, 2, 6, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2921443799777280,[4, 5, 0, 6, 3, 1]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit

def boxR01R : Box := [(9432317002704587,18864634005409174),(367860363105478894,374934600857507334),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR01RL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨10826322805122560,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨28232235256844800,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12320717807863552,[6, 1, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17756874368319744,[4, 0, 2, 6, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2921443799777280,[4, 5, 0, 6, 3, 1]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit

def boxR01RR : Box := [(14148475504056880,18864634005409174),(367860363105478894,374934600857507334),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR01RRL : Box := [(14148475504056880,18864634005409174),(367860363105478894,374934600857507334),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨10826322805122560,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨28232235256844800,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12320717807863552,[6, 1, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17756874368319744,[4, 0, 2, 6, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2921443799777280,[4, 5, 0, 6, 3, 1]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit

def boxR01RRR : Box := [(14148475504056880,18864634005409174),(367860363105478894,374934600857507334),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR01RRRL : Box := [(14148475504056880,18864634005409174),(367860363105478894,374934600857507334),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR01RRRLL : Box := [(14148475504056880,18864634005409174),(367860363105478894,371397481981493114),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR01RRRLLL : Box := [(14148475504056880,16506554754733027),(367860363105478894,371397481981493114),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR01RRRLLL : FullHigh.Rule := .corner [⟨⟨10826322805122560,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨28232235256844800,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12320717807863552,[6, 1, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17756874368319744,[4, 0, 2, 6, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2921443799777280,[4, 5, 0, 6, 3, 1]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLLL : EfficientHigh.check ruleR01RRRLLL boxR01RRRLLL = true := by decide +kernel

theorem areaR01RRRLLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLLL boxR01RRRLLL).symm.trans geometryR01RRRLLL) hit

def boxR01RRRLLR : Box := [(16506554754733027,18864634005409174),(367860363105478894,371397481981493114),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR01RRRLLRL : Box := [(16506554754733027,18864634005409174),(367860363105478894,371397481981493114),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,-1076360310941549),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR01RRRLLRL : FullHigh.Rule := .corner [⟨⟨10826322805122560,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨28232235256844800,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12320717807863552,[6, 1, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17756874368319744,[4, 0, 2, 6, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2921443799777280,[4, 5, 0, 6, 3, 1]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLLRL : EfficientHigh.check ruleR01RRRLLRL boxR01RRRLLRL = true := by decide +kernel

theorem areaR01RRRLLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLLRL boxR01RRRLLRL).symm.trans geometryR01RRRLLRL) hit

def boxR01RRRLLRR : Box := [(16506554754733027,18864634005409174),(367860363105478894,371397481981493114),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def boxR01RRRLLRRL : Box := [(16506554754733027,18864634005409174),(367860363105478894,371397481981493114),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR01RRRLLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 6, 1, 8, 4, 5]⟩,(.cut 3 6 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLLRRL : EfficientHigh.check ruleR01RRRLLRRL boxR01RRRLLRRL = true := by decide +kernel

theorem areaR01RRRLLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLLRRL boxR01RRRLLRRL).symm.trans geometryR01RRRLLRRL) hit

def boxR01RRRLLRRR : Box := [(16506554754733027,18864634005409174),(367860363105478894,371397481981493114),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-1076360310941549,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR01RRRLLRRR : FullHigh.Rule := .corner [⟨⟨10826322805122560,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨28232235256844800,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12320717807863552,[6, 1, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17756874368319744,[4, 0, 2, 6, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2921443799777280,[4, 5, 0, 6, 3, 1]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLLRRR : EfficientHigh.check ruleR01RRRLLRRR boxR01RRRLLRRR = true := by decide +kernel

theorem areaR01RRRLLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLLRRR boxR01RRRLLRRR).symm.trans geometryR01RRRLLRRR) hit

theorem areaR01RRRLLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLLRR 3 hit with left | right
  · exact areaR01RRRLLRRL p w left
  · exact areaR01RRRLLRRR p w right

theorem areaR01RRRLLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLLR 6 hit with left | right
  · exact areaR01RRRLLRL p w left
  · exact areaR01RRRLLRR p w right

theorem areaR01RRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRLL 0 hit with left | right
  · exact areaR01RRRLLL p w left
  · exact areaR01RRRLLR p w right

def boxR01RRRLR : Box := [(14148475504056880,18864634005409174),(371397481981493114,374934600857507334),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR01RRRLR : FullHigh.Rule := .corner [⟨⟨10826322805122560,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨28232235256844800,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12320717807863552,[6, 1, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17756874368319744,[4, 0, 2, 6, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2921443799777280,[4, 5, 0, 6, 3, 1]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRLR : EfficientHigh.check ruleR01RRRLR boxR01RRRLR = true := by decide +kernel

theorem areaR01RRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRLR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRLR boxR01RRRLR).symm.trans geometryR01RRRLR) hit

theorem areaR01RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRL 1 hit with left | right
  · exact areaR01RRRLL p w left
  · exact areaR01RRRLR p w right

def boxR01RRRR : Box := [(14148475504056880,18864634005409174),(367860363105478894,374934600857507334),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR01RRRRL : Box := [(14148475504056880,18864634005409174),(367860363105478894,371397481981493114),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR01RRRRLL : Box := [(14148475504056880,16506554754733027),(367860363105478894,371397481981493114),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR01RRRRLL : FullHigh.Rule := .corner [⟨⟨10826322805122560,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨28232235256844800,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12320717807863552,[6, 1, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17756874368319744,[4, 0, 2, 6, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2921443799777280,[4, 5, 0, 6, 3, 1]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRRLL : EfficientHigh.check ruleR01RRRRLL boxR01RRRRLL = true := by decide +kernel

theorem areaR01RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRLL boxR01RRRRLL).symm.trans geometryR01RRRRLL) hit

def boxR01RRRRLR : Box := [(16506554754733027,18864634005409174),(367860363105478894,371397481981493114),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR01RRRRLRL : Box := [(16506554754733027,18864634005409174),(367860363105478894,371397481981493114),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR01RRRRLRL : FullHigh.Rule := .corner [⟨⟨10826322805122560,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨28232235256844800,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12320717807863552,[6, 1, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17756874368319744,[4, 0, 2, 6, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2921443799777280,[4, 5, 0, 6, 3, 1]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRRLRL : EfficientHigh.check ruleR01RRRRLRL boxR01RRRRLRL = true := by decide +kernel

theorem areaR01RRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRLRL boxR01RRRRLRL).symm.trans geometryR01RRRRLRL) hit

def boxR01RRRRLRR : Box := [(16506554754733027,18864634005409174),(367860363105478894,371397481981493114),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR01RRRRLRRL : Box := [(16506554754733027,18864634005409174),(367860363105478894,371397481981493114),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR01RRRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRRLRRL : EfficientHigh.check ruleR01RRRRLRRL boxR01RRRRLRRL = true := by decide +kernel

theorem areaR01RRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRLRRL boxR01RRRRLRRL).symm.trans geometryR01RRRRLRRL) hit

def boxR01RRRRLRRR : Box := [(16506554754733027,18864634005409174),(367860363105478894,371397481981493114),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR01RRRRLRRR : FullHigh.Rule := .corner [⟨⟨10826322805122560,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨28232235256844800,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12320717807863552,[6, 1, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17756874368319744,[4, 0, 2, 6, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2921443799777280,[4, 5, 0, 6, 3, 1]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRRLRRR : EfficientHigh.check ruleR01RRRRLRRR boxR01RRRRLRRR = true := by decide +kernel

theorem areaR01RRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRLRRR boxR01RRRRLRRR).symm.trans geometryR01RRRRLRRR) hit

theorem areaR01RRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRRLRR 3 hit with left | right
  · exact areaR01RRRRLRRL p w left
  · exact areaR01RRRRLRRR p w right

theorem areaR01RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRRLR 6 hit with left | right
  · exact areaR01RRRRLRL p w left
  · exact areaR01RRRRLRR p w right

theorem areaR01RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRRL 0 hit with left | right
  · exact areaR01RRRRLL p w left
  · exact areaR01RRRRLR p w right

def boxR01RRRRR : Box := [(14148475504056880,18864634005409174),(371397481981493114,374934600857507334),(0,14148475504056880),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR01RRRRR : FullHigh.Rule := .corner [⟨⟨10826322805122560,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨28232235256844800,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12320717807863552,[6, 1, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17756874368319744,[4, 0, 2, 6, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2921443799777280,[4, 5, 0, 6, 3, 1]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR01RRRRR : EfficientHigh.check ruleR01RRRRR boxR01RRRRR = true := by decide +kernel

theorem areaR01RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRRRR boxR01RRRRR).symm.trans geometryR01RRRRR) hit

theorem areaR01RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRRR 1 hit with left | right
  · exact areaR01RRRRL p w left
  · exact areaR01RRRRR p w right

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RRR 7 hit with left | right
  · exact areaR01RRRL p w left
  · exact areaR01RRRR p w right

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 6 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 0 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR01 0 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : stationaryView.lookup (768,61,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,18864634005409174),(367860363105478894,374934600857507334),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR02L : Box := [(0,9432317002704587),(367860363105478894,374934600857507334),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨10826322805122560,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨28232235256844800,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12320717807863552,[6, 1, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17756874368319744,[4, 0, 2, 6, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2921443799777280,[4, 5, 0, 6, 3, 1]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit

def boxR02R : Box := [(9432317002704587,18864634005409174),(367860363105478894,374934600857507334),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR02RL : Box := [(9432317002704587,14148475504056880),(367860363105478894,374934600857507334),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨10826322805122560,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨28232235256844800,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12320717807863552,[6, 1, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17756874368319744,[4, 0, 2, 6, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2921443799777280,[4, 5, 0, 6, 3, 1]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit

def boxR02RR : Box := [(14148475504056880,18864634005409174),(367860363105478894,374934600857507334),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR02RRL : Box := [(14148475504056880,18864634005409174),(367860363105478894,374934600857507334),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-4305441243766195,-2152720621883098),(-10878787173485114,0),(-8610882487532389,0)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨10826322805122560,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨28232235256844800,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12320717807863552,[6, 1, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17756874368319744,[4, 0, 2, 6, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2921443799777280,[4, 5, 0, 6, 3, 1]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit

def boxR02RRR : Box := [(14148475504056880,18864634005409174),(367860363105478894,374934600857507334),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,0),(-8610882487532389,0)]

def boxR02RRRL : Box := [(14148475504056880,18864634005409174),(367860363105478894,374934600857507334),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0)]

def ruleR02RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 1, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,1) (.branch (1,3) .done .done) .done) .done)

theorem geometryR02RRRL : EfficientHigh.check ruleR02RRRL boxR02RRRL = true := by decide +kernel

theorem areaR02RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRL boxR02RRRL).symm.trans geometryR02RRRL) hit

def boxR02RRRR : Box := [(14148475504056880,18864634005409174),(367860363105478894,374934600857507334),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR02RRRRL : Box := [(14148475504056880,18864634005409174),(367860363105478894,371397481981493114),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR02RRRRLL : Box := [(14148475504056880,16506554754733027),(367860363105478894,371397481981493114),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR02RRRRLL : FullHigh.Rule := .corner [⟨⟨10826322805122560,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨28232235256844800,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12320717807863552,[6, 1, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17756874368319744,[4, 0, 2, 6, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2921443799777280,[4, 5, 0, 6, 3, 1]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRRLL : EfficientHigh.check ruleR02RRRRLL boxR02RRRRLL = true := by decide +kernel

theorem areaR02RRRRLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRLL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRLL boxR02RRRRLL).symm.trans geometryR02RRRRLL) hit

def boxR02RRRRLR : Box := [(16506554754733027,18864634005409174),(367860363105478894,371397481981493114),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR02RRRRLRL : Box := [(16506554754733027,18864634005409174),(367860363105478894,371397481981493114),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,-1076360310941549),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR02RRRRLRL : FullHigh.Rule := .corner [⟨⟨10826322805122560,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨28232235256844800,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12320717807863552,[6, 1, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17756874368319744,[4, 0, 2, 6, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2921443799777280,[4, 5, 0, 6, 3, 1]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRRLRL : EfficientHigh.check ruleR02RRRRLRL boxR02RRRRLRL = true := by decide +kernel

theorem areaR02RRRRLRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRLRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRLRL boxR02RRRRLRL).symm.trans geometryR02RRRRLRL) hit

def boxR02RRRRLRR : Box := [(16506554754733027,18864634005409174),(367860363105478894,371397481981493114),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(-8610882487532389,0)]

def boxR02RRRRLRRL : Box := [(16506554754733027,18864634005409174),(367860363105478894,371397481981493114),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR02RRRRLRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRRLRRL : EfficientHigh.check ruleR02RRRRLRRL boxR02RRRRLRRL = true := by decide +kernel

theorem areaR02RRRRLRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRLRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRLRRL boxR02RRRRLRRL).symm.trans geometryR02RRRRLRRL) hit

def boxR02RRRRLRRR : Box := [(16506554754733027,18864634005409174),(367860363105478894,371397481981493114),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-1076360310941549,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR02RRRRLRRR : FullHigh.Rule := .corner [⟨⟨10826322805122560,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨28232235256844800,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12320717807863552,[6, 1, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17756874368319744,[4, 0, 2, 6, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2921443799777280,[4, 5, 0, 6, 3, 1]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRRLRRR : EfficientHigh.check ruleR02RRRRLRRR boxR02RRRRLRRR = true := by decide +kernel

theorem areaR02RRRRLRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRLRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRLRRR boxR02RRRRLRRR).symm.trans geometryR02RRRRLRRR) hit

theorem areaR02RRRRLRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRLRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRRLRR 3 hit with left | right
  · exact areaR02RRRRLRRL p w left
  · exact areaR02RRRRLRRR p w right

theorem areaR02RRRRLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRLR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRRLR 6 hit with left | right
  · exact areaR02RRRRLRL p w left
  · exact areaR02RRRRLRR p w right

theorem areaR02RRRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRL) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRRL 0 hit with left | right
  · exact areaR02RRRRLL p w left
  · exact areaR02RRRRLR p w right

def boxR02RRRRR : Box := [(14148475504056880,18864634005409174),(371397481981493114,374934600857507334),(14148475504056880,28296951008113761),(-21757574346970227,-10878787173485114),(-4305441243766195,0),(-21757574346970227,-10878787173485114),(-2152720621883098,0),(-5439393586742557,0),(-8610882487532389,0)]

def ruleR02RRRRR : FullHigh.Rule := .corner [⟨⟨10826322805122560,[0, 2, 3, 1, 4]⟩,.terminal⟩,⟨⟨28232235256844800,[0, 2, 1, 4]⟩,.terminal⟩,⟨⟨12320717807863552,[6, 1, 8, 4, 5, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩,⟨⟨17756874368319744,[4, 0, 2, 6, 3, 1]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨2921443799777280,[4, 5, 0, 6, 3, 1]⟩,(.cut 2 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR02RRRRR : EfficientHigh.check ruleR02RRRRR boxR02RRRRR = true := by decide +kernel

theorem areaR02RRRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRRRR boxR02RRRRR).symm.trans geometryR02RRRRR) hit

theorem areaR02RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRRR 1 hit with left | right
  · exact areaR02RRRRL p w left
  · exact areaR02RRRRR p w right

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RRR 7 hit with left | right
  · exact areaR02RRRL p w left
  · exact areaR02RRRR p w right

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 6 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 0 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR02 0 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : stationaryView.lookup (768,61,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(3537118876014220,7074237752028440),(-27196967933712784,-24477271140341506),(-11113699253504401,-8610882487532389),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-9518938776799475,-8159090380113836),(-5381801554707744,-4305441243766195)]

def ruleR03 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 10, 1, 8]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03 : EfficientHigh.check ruleR03 boxR03 = true := by decide +kernel

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03 boxR03).symm.trans geometryR03) hit

theorem source_R03 : stationaryView.lookup (768,389,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-27196967933712784,-24477271140341506),(-11231442082738316,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8814755758919838),(-10878787173485114,-8159090380113836),(-6458161865649292,-4305441243766195)]

def ruleR04 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 10, 1, 8]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04 : EfficientHigh.check ruleR04 boxR04 = true := by decide +kernel

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04 boxR04).symm.trans geometryR04) hit

theorem source_R04 : stationaryView.lookup (768,389,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-11357248877321015,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-10557717990002496),(-8839014578456656,-8159090380113836),(-6458161865649292,-4305441243766195)]

def ruleR05 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05 : EfficientHigh.check ruleR05 boxR05 = true := by decide +kernel

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05 boxR05).symm.trans geometryR05) hit

theorem source_R05 : stationaryView.lookup (768,398,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,75458536021636699),(360786125353450453,367860363105478894),(3537118876014220,7074237752028440),(-27196967933712784,-24477271140341506),(-11150162557815414,-10763603109415486),(-21757574346970227,-19037877553598949),(-15292152678721614,-12916323731298583),(-8839014578456656,-8159090380113836),(-4305441243766195,-2296711150321267)]

def ruleR06 : FullHigh.Rule := .corner [⟨⟨40898075128686848,[4, 9, 2, 1]⟩,.terminal⟩,⟨⟨11294415458297856,[4, 9, 2, 1, 12]⟩,.terminal⟩,⟨⟨164923237044480,[4, 6, 2, 1, 12]⟩,.terminal⟩,⟨⟨19700180213898752,[4, 6, 2, 7, 1]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR06 : EfficientHigh.check ruleR06 boxR06 = true := by decide +kernel

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06 boxR06).symm.trans geometryR06) hit

theorem source_R06 : stationaryView.lookup (768,538,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-27196967933712784,-24477271140341506),(-11469379140555315,-10763603109415486),(-21757574346970227,-16318180760227671),(-12916323731298583,-10266635574278763),(-10878787173485114,-8159090380113836),(-4305441243766195,-2152720621883098)]

def ruleR07 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 7, 1, 8, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07 : EfficientHigh.check ruleR07 boxR07 = true := by decide +kernel

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07 boxR07).symm.trans geometryR07) hit

theorem source_R07 : stationaryView.lookup (768,538,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,70742377520284405),(367860363105478894,382008838609535774),(0,7074237752028440),(-24477271140341506,-21757574346970227),(-4305441243766195,-2152720621883098),(-21757574346970227,-16318180760227671),(-11507593444401450,-8610882487532389),(-10878787173485114,-8159090380113836),(-2152720621883098,0)]

def ruleR08 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 7, 1, 8, 4]⟩,.terminal⟩] .done

theorem geometryR08 : EfficientHigh.check ruleR08 boxR08 = true := by decide +kernel

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08 boxR08).symm.trans geometryR08) hit

theorem source_R08 : stationaryView.lookup (768,741,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(339563412097365133,346637649849393573),(3537118876014220,7074237752028440),(-21757574346970227,-20397725950284588),(-9265996265456032,-8610882487532389),(-16318180760227671,-13598483966856393),(-8610882487532389,-7072314504242074),(-6799241983428197,-5439393586742557),(-4305441243766195,-2152720621883098)]

def ruleR09 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 7, 10, 1, 5, 4]⟩,.terminal⟩] .done

theorem geometryR09 : EfficientHigh.check ruleR09 boxR09 = true := by decide +kernel

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09 boxR09).symm.trans geometryR09) hit

theorem source_R09 : stationaryView.lookup (768,1916,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(63668139768255964,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR10L : Box := [(63668139768255964,64847179393594037),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨1396896076442880,[9, 2, 1, 12, 0]⟩,.terminal⟩,⟨⟨50332606513660928,[2, 1, 4, 12, 0, 9]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨20328091447824128,[9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit

def boxR10R : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-3229080932824647,-2152720621883098)]

def boxR10RL : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-3229080932824647,-2690900777353873)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨1396896076442880,[9, 2, 1, 12, 0]⟩,.terminal⟩,⟨⟨50332606513660928,[2, 1, 4, 12, 0, 9]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨20328091447824128,[9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit

def boxR10RR : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6119317785085377,-5439393586742557),(-2690900777353873,-2152720621883098)]

def boxR10RRL : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-6119317785085377,-5779355685913967),(-2690900777353873,-2152720621883098)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨1396896076442880,[9, 2, 1, 12, 0]⟩,.terminal⟩,⟨⟨50332606513660928,[2, 1, 4, 12, 0, 9]⟩,(.cut 1 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨20328091447824128,[9, 2, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit

def boxR10RRR : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-5779355685913967,-5439393586742557),(-2690900777353873,-2152720621883098)]

def boxR10RRRL : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-12916323731298583,-10763603109415486),(-5779355685913967,-5439393586742557),(-2690900777353873,-2152720621883098)]

def ruleR10RRRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10RRRL : EfficientHigh.check ruleR10RRRL boxR10RRRL = true := by decide +kernel

theorem areaR10RRRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRL boxR10RRRL).symm.trans geometryR10RRRL) hit

def boxR10RRRR : Box := [(64847179393594037,66026219018932111),(339563412097365133,346637649849393573),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-13598483966856393,-10878787173485114),(-10763603109415486,-8610882487532389),(-5779355685913967,-5439393586742557),(-2690900777353873,-2152720621883098)]

def ruleR10RRRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 5, 12, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10RRRR : EfficientHigh.check ruleR10RRRR boxR10RRRR = true := by decide +kernel

theorem areaR10RRRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRRR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRRR boxR10RRRR).symm.trans geometryR10RRRR) hit

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RRR 6 hit with left | right
  · exact areaR10RRRL p w left
  · exact areaR10RRRR p w right

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 7 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR10 0 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : stationaryView.lookup (768,1969,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(1768559438007110,3537118876014220),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def boxR11L : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(1768559438007110,3537118876014220),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,-1614540466412324)]

def boxR11LL : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(1768559438007110,3537118876014220),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-6799241983428197,-6119317785085377),(-2152720621883098,-1614540466412324)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨53384929287230976,[9, 2, 1, 12, 4]⟩,.terminal⟩,⟨⟨18672664750696960,[9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit

def boxR11LR : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(1768559438007110,3537118876014220),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-6119317785085377,-5439393586742557),(-2152720621883098,-1614540466412324)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 12, 4, 0]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,3) .done .done))

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(63668139768255964,66026219018932111),(343100530973379353,346637649849393573),(1768559438007110,3537118876014220),(-19037877553598949,-17678029156913310),(-10225422953944712,-9687242798473938),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-1614540466412324,-1076360310941549)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨53384929287230976,[9, 2, 1, 12, 4]⟩,.terminal⟩,⟨⟨18672664750696960,[9, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : stationaryView.lookup (768,2055,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(63668139768255964,66026219018932111),(346637649849393573,353711887601422013),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10549012712066775,-9687242798473938),(-16318180760227671,-13598483966856393),(-10763603109415486,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,-529456142560602)]

def ruleR12 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 8, 12]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12 : EfficientHigh.check ruleR12 boxR12 = true := by decide +kernel

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12 boxR12).symm.trans geometryR12) hit

theorem source_R12 : stationaryView.lookup (768,2055,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(63668139768255964,66026219018932111),(360786125353450453,367860363105478894),(0,3537118876014220),(-19037877553598949,-17678029156913310),(-10379412194131585,-9687242798473938),(-18608591915102202,-16318180760227671),(-12916323731298583,-11436874680460745),(-6799241983428197,-5439393586742557),(-2152720621883098,-1295100505130903)]

def ruleR13 : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 7, 1, 8, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR13 : EfficientHigh.check ruleR13 boxR13 = true := by decide +kernel

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13 boxR13).symm.trans geometryR13) hit

theorem source_R13 : stationaryView.lookup (768,2055,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,63668139768255964),(346637649849393573,353711887601422013),(0,3537118876014220),(-17678029156913310,-16318180760227671),(-9342283640263986,-8610882487532389),(-16318180760227671,-13598483966856393),(-8610882487532389,-7024599406622038),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR14 : FullHigh.Rule := .corner [⟨⟨55676157099596800,[9, 2, 1, 4, 12]⟩,.terminal⟩,⟨⟨1416751704604160,[9, 2, 10, 1, 12]⟩,.terminal⟩,⟨⟨12737480796147200,[9, 2, 1, 8, 12]⟩,.terminal⟩,⟨⟨2227204437579776,[9, 6, 2, 1, 12]⟩,.terminal⟩] .done

theorem geometryR14 : EfficientHigh.check ruleR14 boxR14 = true := by decide +kernel

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14 boxR14).symm.trans geometryR14) hit

theorem source_R14 : stationaryView.lookup (768,2076,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(63668139768255964,66026219018932111),(353711887601422013,360786125353450453),(3537118876014220,7074237752028440),(-17678029156913310,-16318180760227671),(-10763603109415486,-9687242798473938),(-19037877553598949,-16318180760227671),(-12916323731298583,-10763603109415486),(-6799241983428197,-5439393586742557),(-2152720621883098,-1076360310941549)]

def ruleR15 : FullHigh.Rule := .corner [⟨⟨56066879715248384,[9, 2, 1, 4, 0]⟩,.terminal⟩,⟨⟨2042092513349120,[6, 2, 1, 11, 12, 0, 9]⟩,.terminal⟩,⟨⟨13948621809330432,[6, 2, 7, 1, 12, 0, 9]⟩,.terminal⟩] .done

theorem geometryR15 : EfficientHigh.check ruleR15 boxR15 = true := by decide +kernel

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w :=
  FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15 boxR15).symm.trans geometryR15) hit

theorem source_R15 : stationaryView.lookup (768,2089,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.LateFirstP0768B000
