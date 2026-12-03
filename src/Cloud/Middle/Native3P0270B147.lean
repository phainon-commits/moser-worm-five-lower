import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B147
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR00L : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(0,1179039625338073),(113187804032455044,116724922908469264),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 4, 7, 0, 5, 1]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR00RRL : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR00RRL : native3View.lookup (270,9878,4,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9878,4,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 2 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 1 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (270,9878,3,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,1179039625338073),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-11218749272656524),(10225422953944710,10763603109415485),(-4759469388399738,-4419507289228328),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-11558711371827934,-11218749272656524),(10225422953944710,10763603109415485),(-4759469388399738,-4419507289228328),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨20484601430923264,[6, 4, 12, 0, 2, 5, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16629666863303424,[4, 0, 10, 1, 11, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10058003683234048,[4, 0, 9, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15404639806382080,[8, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8414244346676480,[4, 0, 9, 3, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1066437907408640,[6, 4, 12, 0, 10, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,1) (.branch (0,3) (.branch (1,0) .done .done) .done) .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-11218749272656524),(10225422953944710,10763603109415485),(-4759469388399738,-4419507289228328),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11558711371827934,-11218749272656524),(10225422953944710,10763603109415485),(-4759469388399738,-4419507289228328),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01RLL : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11558711371827934,-11218749272656524),(10225422953944710,10763603109415485),(-4759469388399738,-4419507289228328),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11558711371827934,-11218749272656524),(10225422953944710,10763603109415485),(-4759469388399738,-4419507289228328),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨20484601430923264,[6, 4, 12, 0, 2, 5, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16629666863303424,[4, 0, 10, 1, 11, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10058003683234048,[4, 0, 9, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15404639806382080,[8, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8414244346676480,[4, 0, 9, 3, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1066437907408640,[6, 4, 12, 0, 10, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-11558711371827934,-11218749272656524),(10225422953944710,10763603109415485),(-4759469388399738,-4419507289228328),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨20484601430923264,[6, 4, 12, 0, 2, 5, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16629666863303424,[4, 0, 10, 1, 11, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨10058003683234048,[4, 0, 9, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨15404639806382080,[8, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8414244346676480,[4, 0, 9, 3, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1066437907408640,[6, 4, 12, 0, 10, 1]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩] (.branch (0,1) .done .done)

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 1 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,9880,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(0,7074237752028440),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR02L : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(0,7074237752028440),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(0,7074237752028440),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(1179039625338073,2358079250676146),(113187804032455044,116724922908469264),(0,7074237752028440),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨47758025627435008,[0, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨24299568410492928,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02RRL : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(0,3537118876014220),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR02RRL : native3View.lookup (270,9884,1,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9884,1,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR02RRR : native3View.lookup (270,9884,2,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9884,2,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 2 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 1 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (270,9884,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03L : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(1179039625338073,2358079250676146),(113187804032455044,116724922908469264),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨47758025627435008,[0, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨24299568410492928,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 6, 4]⟩,(.cut 2 5 true (.side 5 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (1,3) .done (.branch (0,3) (.branch (1,0) (.branch (0,0) .done (.branch (2,1) .done (.branch (2,3) (.branch (2,0) .done .done) .done))) .done) .done)))

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 2 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 1 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (270,9884,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR04L : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(1179039625338073,2358079250676146),(113187804032455044,116724922908469264),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨47758025627435008,[0, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨24299568410492928,[0, 2, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RRL : native3View.lookup (270,9884,3,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9884,3,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 2 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (270,9884,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR05L : Box := [(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(0,3537118876014220),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RLR : native3View.lookup (270,9885,2,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9885,2,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (2,3) .done (.branch (1,1) .done .done))

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR05RRR : native3View.lookup (270,9885,3,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9885,3,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 2 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (270,9885,3,0) = some boxR05 := by native_decide

def boxR06 : Box := [(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR06L : Box := [(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RLL : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06RLL : native3View.lookup (270,9885,4,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9885,4,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR06RRL : native3View.lookup (270,9885,5,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9885,5,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 2 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (270,9885,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR07L : Box := [(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RLL : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR07RLL : native3View.lookup (270,9885,6,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9885,6,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (2,3) (.branch (2,1) .done (.branch (1,1) .done .done)) .done)

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR07RRL : native3View.lookup (270,9885,7,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9885,7,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(9687242798473936,10225422953944710),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 2 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 8 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (270,9885,6,0) = some boxR07 := by native_decide

def boxR08 : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR08L : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(1179039625338073,2358079250676146),(113187804032455044,116724922908469264),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RL : FullHigh.Rule := .corner [⟨⟨47758025627435008,[0, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨24299568410492928,[0, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08RL : EfficientHigh.check ruleR08RL boxR08RL = true := by decide +kernel

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RL boxR08RL).symm.trans geometryR08RL) hit)

def boxR08RR : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(0,3537118876014220),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR08RRL : native3View.lookup (270,9886,1,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9886,1,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR08RRR : native3View.lookup (270,9886,2,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9886,2,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 2 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (270,9886,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09L : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(1179039625338073,2358079250676146),(113187804032455044,116724922908469264),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨47758025627435008,[0, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨24299568410492928,[0, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09RRL : native3View.lookup (270,9886,3,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9886,3,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 2 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (270,9886,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR10L : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(1179039625338073,2358079250676146),(113187804032455044,116724922908469264),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨47758025627435008,[0, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨24299568410492928,[0, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR10RRL : native3View.lookup (270,9886,4,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9886,4,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 2 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (270,9886,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11L : Box := [(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨33590411141524480,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩,⟨⟨17366388169817856,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨21100794726585600,[0, 2, 1, 6, 4]⟩,.terminal⟩] (.branch (1,0) (.branch (0,3) (.branch (0,0) .done .done) .done) .done)

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4, 12, 9]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 2 5 true (.side 9 true) .terminal .terminal))⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 1 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (270,9887,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR12L : Box := [(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨33590411141524480,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩,⟨⟨17366388169817856,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨21100794726585600,[0, 2, 1, 6, 4]⟩,.terminal⟩] (.branch (1,0) (.branch (0,3) (.branch (0,0) .done .done) .done) .done)

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 2 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 1 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (270,9887,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR13L : Box := [(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨33590411141524480,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩,⟨⟨17366388169817856,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨21100794726585600,[0, 2, 1, 6, 4]⟩,.terminal⟩] (.branch (1,0) (.branch (0,3) (.branch (0,0) .done .done) .done) .done)

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13RRL : native3View.lookup (270,9887,0,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9887,0,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 2 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 1 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,9887,4,0) = some boxR13 := by native_decide

def boxR14 : Box := [(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR14L : Box := [(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(1179039625338073,2358079250676146),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(1179039625338073,2358079250676146),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨33590411141524480,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩,⟨⟨17366388169817856,[0, 8, 1, 6, 4]⟩,.terminal⟩,⟨⟨21100794726585600,[0, 2, 1, 6, 4]⟩,.terminal⟩] (.branch (1,0) (.branch (0,3) (.branch (0,0) .done .done) .done) .done)

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR14RRL : native3View.lookup (270,9887,1,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9887,1,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(10225422953944710,10763603109415485),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,9887,5,0) = some boxR14 := by native_decide

def boxR15 : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR15L : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,4305441243766194)]

def boxR15LL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 10, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (1,3) .done .done)))

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨37595957114432768,[6, 4, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨18324331045625344,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨16137305877869824,[4, 0, 2, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR15LRR : native3View.lookup (270,9889,2,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9889,2,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 1 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 8 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR15RL : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(2358079250676146,4716158501352293),(120262041784483484,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(2358079250676146,4716158501352293),(120262041784483484,123799160660497704),(0,7074237752028440),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨37595957114432768,[6, 4, 0, 2, 5, 1]⟩,.terminal⟩,⟨⟨18324331045625344,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨16137305877869824,[4, 0, 2, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(2358079250676146,4716158501352293),(123799160660497704,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(8610882487532388,9687242798473936),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR15RRR : native3View.lookup (270,9889,3,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9889,3,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 1 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,9889,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B147
