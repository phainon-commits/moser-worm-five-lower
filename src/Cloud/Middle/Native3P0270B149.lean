import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0270B149
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR00L : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00RL : Box := [(0,1179039625338073),(113187804032455044,116724922908469264),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨53602081739368448,[0, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨18455512298559488,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR00RRL : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR00RRL : native3View.lookup (270,9902,2,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9902,2,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R00 : hybridView.lookup (270,9902,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR01L : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(0,1179039625338073),(113187804032455044,116724922908469264),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨53602081739368448,[0, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨18455512298559488,[0, 1, 6, 4, 7]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR01RRL : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR01RRL : native3View.lookup (270,9902,3,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9902,3,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 2 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 1 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (270,9902,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR02L : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(1179039625338073,2358079250676146),(113187804032455044,116724922908469264),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨47758025627435008,[0, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨24299568410492928,[0, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR02RRL : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(0,3537118876014220),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR02RRL : native3View.lookup (270,9905,0,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9905,0,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR02RRR : native3View.lookup (270,9905,1,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9905,1,0),boxR02RRR,exactR02RRR,hit⟩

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

theorem source_R02 : hybridView.lookup (270,9905,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03L : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03RL : Box := [(1179039625338073,2358079250676146),(113187804032455044,116724922908469264),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨47758025627435008,[0, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨24299568410492928,[0, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR03RRL : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR03RRL : native3View.lookup (270,9905,2,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9905,2,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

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

theorem source_R03 : hybridView.lookup (270,9905,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR04L : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(1179039625338073,2358079250676146),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(1179039625338073,2358079250676146),(113187804032455044,116724922908469264),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨47758025627435008,[0, 5, 1, 6, 4]⟩,.terminal⟩,⟨⟨24299568410492928,[0, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR04RRL : native3View.lookup (270,9905,3,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9905,3,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(1179039625338073,2358079250676146),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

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

theorem source_R04 : hybridView.lookup (270,9905,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR05L : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(0,3537118876014220),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR05RLR : native3View.lookup (270,9909,0,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9909,0,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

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

theorem source_R05 : hybridView.lookup (270,9909,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR06L : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06RLL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(0,3537118876014220),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR06RLL : native3View.lookup (270,9909,1,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9909,1,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR06RLR : native3View.lookup (270,9909,2,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9909,2,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 2 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(0,7074237752028440),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(0,3537118876014220),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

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

theorem source_R06 : hybridView.lookup (270,9909,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR07L : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RLL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07RLL : native3View.lookup (270,9909,3,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9909,3,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RRL : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR07RRL : native3View.lookup (270,9909,4,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9909,4,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R07 : hybridView.lookup (270,9909,4,0) = some boxR07 := by native_decide

def boxR08 : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR08L : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(2358079250676146,3537118876014219),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RLL : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR08RLL : native3View.lookup (270,9909,5,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9909,5,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(2358079250676146,3537118876014219),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 2 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RRL : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR08RRL : native3View.lookup (270,9909,6,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9909,6,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(2358079250676146,3537118876014219),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR08RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08RRR : EfficientHigh.check ruleR08RRR boxR08RRR = true := by decide +kernel

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRR boxR08RRR).symm.trans geometryR08RRR) hit)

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

theorem source_R08 : hybridView.lookup (270,9909,5,0) = some boxR08 := by native_decide

def boxR09 : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR09L : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RLL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09RLL : native3View.lookup (270,9911,2,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9911,2,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RRL : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR09RRL : native3View.lookup (270,9911,3,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9911,3,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R09 : hybridView.lookup (270,9911,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR10L : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(3537118876014219,4716158501352293),(120262041784483484,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RLL : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR10RLL : native3View.lookup (270,9911,4,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9911,4,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(3537118876014219,4716158501352293),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 2 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR10RRL : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR10RRL : native3View.lookup (270,9911,5,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9911,5,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(3537118876014219,4716158501352293),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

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

theorem source_R10 : hybridView.lookup (270,9911,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR11L : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RL : Box := [(0,1179039625338073),(113187804032455044,116724922908469264),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR11RRL : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR11RRL : native3View.lookup (270,9913,3,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9913,3,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 2 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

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

theorem source_R11 : hybridView.lookup (270,9913,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR12L : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(0,1179039625338073),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12RL : Box := [(0,1179039625338073),(113187804032455044,116724922908469264),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(7074237752028440,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR12RRL : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(7074237752028440,10611356628042660),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

theorem exactR12RRL : native3View.lookup (270,9913,4,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9913,4,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(0,1179039625338073),(116724922908469264,120262041784483484),(10611356628042660,14148475504056880),(-11558711371827934,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4079545190056918),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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

theorem source_R12 : hybridView.lookup (270,9913,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-11218749272656524,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4419507289228328),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4419507289228328),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13LL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4419507289228328),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR13LLL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4419507289228328),(10763603109415485,11839963420357033),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR13LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 5, 1, 6, 4, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13LLL : EfficientHigh.check ruleR13LLL boxR13LLL = true := by decide +kernel

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLL boxR13LLL).symm.trans geometryR13LLL) hit)

def boxR13LLR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4419507289228328),(11839963420357033,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR13LLR : native3View.lookup (270,9916,0,0) = some boxR13LLR := by native_decide

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9916,0,0),boxR13LLR,exactR13LLR,hit⟩

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4419507289228328),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR13LRL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4419507289228328),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13LRL : native3View.lookup (270,9916,1,0) = some boxR13LRL := by native_decide

theorem areaR13LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9916,1,0),boxR13LRL,exactR13LRL,hit⟩

def boxR13LRR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4419507289228328),(11839963420357033,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR13LRR : native3View.lookup (270,9916,2,0) = some boxR13LRR := by native_decide

theorem areaR13LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9916,2,0),boxR13LRR,exactR13LRR,hit⟩

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LR 6 hit with left | right
  · exact areaR13LRL p w left
  · exact areaR13LRR p w right

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 7 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-11218749272656524,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4419507289228328),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (270,9916,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-11218749272656524,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4419507289228328),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4419507289228328),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14LL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4419507289228328),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR14LLL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4419507289228328),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR14LLL : native3View.lookup (270,9916,3,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9916,3,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4419507289228328),(11839963420357033,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR14LLR : native3View.lookup (270,9916,4,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9916,4,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4419507289228328),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR14LRL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4419507289228328),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR14LRL : native3View.lookup (270,9916,5,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9916,5,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-11218749272656524,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4419507289228328),(11839963420357033,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR14LRR : native3View.lookup (270,9916,6,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9916,6,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 6 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-11218749272656524,-10878787173485114),(10763603109415485,11301783264886259),(-4759469388399738,-4419507289228328),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (270,9916,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,1179039625338073),(120262041784483484,127336279536511924),(0,7074237752028440),(-11218749272656524,-10878787173485114),(11301783264886259,11839963420357033),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(0,7074237752028440),(-11218749272656524,-10878787173485114),(11301783264886259,11839963420357033),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15LL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(0,3537118876014220),(-11218749272656524,-10878787173485114),(11301783264886259,11839963420357033),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 10, 1, 6, 4, 12, 9]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(11301783264886259,11839963420357033),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR15LRL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(11301783264886259,11839963420357033),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR15LRL : native3View.lookup (270,9924,0,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9924,0,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-11218749272656524,-10878787173485114),(11301783264886259,11839963420357033),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

theorem exactR15LRR : native3View.lookup (270,9924,1,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(270,9924,1,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 7 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(0,7074237752028440),(-11218749272656524,-10878787173485114),(11301783264886259,11839963420357033),(-5439393586742557,-4759469388399738),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (270,9924,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0270B149
