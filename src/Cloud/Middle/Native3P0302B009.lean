import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0302B009
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,14148475504056880),(-1359848396685640,0),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR00L : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(0,7074237752028440),(-1359848396685640,0),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 6, 4, 12]⟩,(.rotate 6 .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (1,3) .done .done)) .done)

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-1359848396685640,0),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(8610882487532388,12916323731298582),(-5439393586742557,0),(4305441243766194,8610882487532388)]

def boxR00RL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-1359848396685640,0),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(8610882487532388,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def boxR00RLL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-1359848396685640,0),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(8610882487532388,10763603109415485),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 6, 4, 12]⟩,.terminal⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-1359848396685640,0),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(4305441243766194,8610882487532388)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 12]⟩,(.rotate 7 .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 6 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-1359848396685640,0),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(8610882487532388,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def boxR00RRL : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-1359848396685640,0),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(8610882487532388,10763603109415485),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR00RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR00RRL : EfficientHigh.check ruleR00RRL boxR00RRL = true := by decide +kernel

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRL boxR00RRL).symm.trans geometryR00RRL) hit)

def boxR00RRR : Box := [(0,4716158501352293),(113187804032455044,120262041784483484),(7074237752028440,14148475504056880),(-1359848396685640,0),(9687242798473936,10763603109415485),(2719696793371278,4079545190056917),(10763603109415485,12916323731298582),(-2719696793371279,0),(4305441243766194,8610882487532388)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (0,3) (.branch (1,3) .done (.branch (1,1) .done .done)) .done) .done)

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 6 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 7 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (302,583,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,14148475504056880),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01L : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01LL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR01LLL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-5439393586742557,-4759469388399738),(8610882487532388,9687242798473936),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 12, 0]⟩,(.cut 1 5 true (.side 3 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-5439393586742557,-4759469388399738),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨29054452825890048,[4, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14707718708197120,[6, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11990707131714048,[2, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8988353767142400,[6, 4, 12, 0, 9, 5, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7316361604984320,[4, 0, 9, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 4 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(7074237752028440,10611356628042660),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨29054452825890048,[4, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14707718708197120,[6, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11990707131714048,[2, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8988353767142400,[6, 4, 12, 0, 9, 5, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7316361604984320,[4, 0, 9, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR01RL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def boxR01RLL : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(8610882487532388,9687242798473936),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨29054452825890048,[4, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14707718708197120,[6, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11990707131714048,[2, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8988353767142400,[6, 4, 12, 0, 9, 5, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7316361604984320,[4, 0, 9, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 4 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(0,1179039625338073),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨29054452825890048,[4, 0, 2, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨14707718708197120,[6, 4, 12, 0, 9, 2, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨11990707131714048,[2, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8988353767142400,[6, 4, 12, 0, 9, 5, 10, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨7316361604984320,[4, 0, 9, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 7 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (302,588,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR02L : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RL : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨9802250647005952,[4, 0, 8, 3, 1, 6]⟩,.terminal⟩,⟨⟨36531605706193408,[4, 0, 2, 8, 3, 1, 6]⟩,.terminal⟩,⟨⟨1924975555730944,[10, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14151687912554496,[8, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4327030630388992,[6, 4, 0, 9, 10, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3418636672869120,[4, 0, 9, 3, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1901406913185024,[4, 0, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) .done .done)

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR02RRL : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

theorem exactR02RRL : native3View.lookup (302,592,0,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,592,0,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-5439393586742557,-4759469388399738),(8610882487532388,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨9802250647005952,[4, 0, 8, 3, 1, 6]⟩,.terminal⟩,⟨⟨36531605706193408,[4, 0, 2, 8, 3, 1, 6]⟩,.terminal⟩,⟨⟨1924975555730944,[10, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨14151687912554496,[8, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨4327030630388992,[6, 4, 0, 9, 10, 1]⟩,(.cut 1 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3418636672869120,[4, 0, 9, 3, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨1901406913185024,[4, 0, 10, 1, 11, 6]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (1,0) .done .done) .done)

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 7 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 2 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 8 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (302,592,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,4305441243766194)]

def boxR03L : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(0,2152720621883097)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨15260857703864832,[6, 4, 12, 0, 2, 5, 1]⟩,(.cut 0 4 true (.side 4 true) .terminal .terminal)⟩,⟨⟨18060936826263808,[12, 0, 2, 8, 10, 1, 11, 6, 4]⟩,(.cut 2 7 true (.side 8 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2516204750486784,[4, 0, 9, 8, 5, 10, 1, 11, 6]⟩,(.cut 3 8 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨9380535753692160,[2, 3, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 4 true (.side 3 true) .terminal .terminal)⟩,⟨⟨18771163093704960,[4, 0, 9, 3, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨4423632969295104,[4, 0, 5, 10, 1, 11, 6]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨3644262940620288,[4, 0, 9, 5, 1, 11, 6]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,0) .done (.branch (2,3) .done (.branch (0,3) (.branch (2,0) .done .done) .done))) .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (302,601,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(0,7074237752028440),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR04L : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(0,7074237752028440),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(0,7074237752028440),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RL : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(0,3537118876014220),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR04RRL : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR04RRL : native3View.lookup (302,602,0,0) = some boxR04RRL := by native_decide

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,602,0,0),boxR04RRL,exactR04RRL,hit⟩

def boxR04RRR : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR04RRR : native3View.lookup (302,602,1,0) = some boxR04RRR := by native_decide

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,602,1,0),boxR04RRR,exactR04RRR,hit⟩

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 7 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 2 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (302,602,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,4305441243766194)]

def boxR05L : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(0,2152720621883097)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 10, 1, 6, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RL : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RLL : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR05RLL : native3View.lookup (302,602,5,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,602,5,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR05RLR : native3View.lookup (302,602,6,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,602,6,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR05RRL : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR05RRL : native3View.lookup (302,602,7,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,602,7,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(679924198342819,1359848396685639),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR05RRR : native3View.lookup (302,602,8,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,602,8,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 7 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (302,602,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(0,7074237752028440),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06L : Box := [(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(0,3537118876014220),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨49537888848139008,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩,⟨⟨12626040974383360,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨9893664215405568,[10, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR06RL : Box := [(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨49537888848139008,[4, 0, 2, 5, 1, 6]⟩,.terminal⟩,⟨⟨12626040974383360,[0, 2, 1, 6, 4]⟩,.terminal⟩,⟨⟨9893664215405568,[10, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,0) .done .done) .done)

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(8610882487532388,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR06RRL : Box := [(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(8610882487532388,9687242798473936),(0,679924198342819),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(1179039625338073,2358079250676146),(120262041784483484,122030601222490594),(3537118876014220,7074237752028440),(-4759469388399738,-4079545190056918),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR06RRR : native3View.lookup (302,604,0,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,604,0,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 4 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 7 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 2 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (302,604,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07L : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07LL : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4, 12, 0]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07LRL : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,11839963420357033),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(11839963420357033,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 6, 4, 12]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 6 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 7 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR07RL : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 7 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (302,610,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08L : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08LL : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR08LLL : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR08LLL : native3View.lookup (302,610,0,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,610,0,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(11839963420357033,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR08LLR : native3View.lookup (302,610,1,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,610,1,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 6 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR08LRL : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR08LRL : native3View.lookup (302,610,2,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,610,2,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(11839963420357033,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR08LRR : native3View.lookup (302,610,3,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,610,3,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 6 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 7 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR08RL : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR08RLL : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,11839963420357033),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR08RLL : native3View.lookup (302,610,4,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,610,4,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(11839963420357033,12916323731298582),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR08RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR08RLR : EfficientHigh.check ruleR08RLR boxR08RLR = true := by decide +kernel

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLR boxR08RLR).symm.trans geometryR08RLR) hit)

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 6 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4759469388399738,-4419507289228328),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (2,3) (.branch (2,1) .done (.branch (1,1) .done .done)) .done)

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 7 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (302,610,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,14148475504056880),(-4419507289228328,-4079545190056918),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09L : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(7074237752028440,10611356628042660),(-4419507289228328,-4079545190056918),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨5338127443736064,[4, 0, 9, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18631240398571008,[2, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8486495290302208,[4, 0, 9, 8, 3, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20416807447977728,[4, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19184923457340928,[6, 4, 12, 0, 9, 8, 3, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (1,0) .done .done) .done)

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4419507289228328,-4079545190056918),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR09RL : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4419507289228328,-4079545190056918),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-5439393586742557,-4079545190056918),(2152720621883097,4305441243766194)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 6, 4, 12]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(1179039625338073,2358079250676146),(123799160660497704,127336279536511924),(10611356628042660,14148475504056880),(-4419507289228328,-4079545190056918),(9687242798473936,10763603109415485),(0,679924198342819),(10763603109415485,12916323731298582),(-4079545190056918,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨5338127443736064,[4, 0, 9, 2, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨18631240398571008,[2, 1, 11, 6, 4, 12, 0]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨8486495290302208,[4, 0, 9, 8, 3, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨20416807447977728,[4, 0, 9, 8, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩,⟨⟨19184923457340928,[6, 4, 12, 0, 9, 8, 3, 1]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 7 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (302,611,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(0,2358079250676146),(120262041784483484,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨30601251546904576,[6, 4, 7, 12, 0, 9, 8, 5, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨17749402649756160,[6, 4, 7, 12, 0, 9, 5, 1]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14964874923544576,[6, 4, 7, 12, 0, 2, 3, 1]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4710152872859904,[6, 4, 7, 12, 0, 8, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4031912044862720,[6, 4, 7, 12, 0, 2, 8, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def boxR10RL : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(0,3537118876014220),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4, 12, 9]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(0,2358079250676146),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-4079545190056918,-2719696793371279),(8610882487532388,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-5439393586742557,-2719696793371279),(2152720621883097,4305441243766194)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨30601251546904576,[6, 4, 7, 12, 0, 9, 8, 5, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 0 true) .terminal .terminal) .terminal)⟩,⟨⟨17749402649756160,[6, 4, 7, 12, 0, 9, 5, 1]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨14964874923544576,[6, 4, 7, 12, 0, 2, 3, 1]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨4710152872859904,[6, 4, 7, 12, 0, 8, 1]⟩,(.cut 1 5 true (.side 7 true) .terminal .terminal)⟩,⟨⟨4031912044862720,[6, 4, 7, 12, 0, 2, 8, 10, 1]⟩,(.cut 1 6 true (.side 7 true) (.cut 1 5 true (.side 12 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 2 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 1 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (302,613,0,0) = some boxR10 := by native_decide

def boxR11 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(0,1359848396685639),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR11L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(0,1359848396685639),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR11LL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(0,1359848396685639),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def boxR11LLL : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(0,1359848396685639),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

theorem exactR11LLL : native3View.lookup (302,623,1,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,623,1,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(0,1359848396685639),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨11457709041982720,[6, 4, 7, 12, 0, 2, 5, 10, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨39744863763914752,[6, 4, 7, 12, 0, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 6 true (.side 4 true) (.cut 2 6 true (.side 12 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3146788258579968,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1295752404901120,[11, 6, 4, 7, 12, 0, 9, 2, 5, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 2 6 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5761164630455808,[10, 1, 11, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9573367884185600,[11, 6, 4, 7, 12, 0, 9, 2, 3, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 2 6 true (.side 12 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1077948053907968,[10, 1, 11, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 1 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(0,1359848396685639),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR11LRL : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(0,1359848396685639),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR11LRL : native3View.lookup (302,623,2,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,623,2,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(0,1359848396685639),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR11LRR : FullHigh.Rule := .corner [⟨⟨11457709041982720,[6, 4, 7, 12, 0, 2, 5, 10, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨39744863763914752,[6, 4, 7, 12, 0, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 6 true (.side 4 true) (.cut 2 6 true (.side 12 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3146788258579968,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1295752404901120,[11, 6, 4, 7, 12, 0, 9, 2, 5, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 2 6 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5761164630455808,[10, 1, 11, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9573367884185600,[11, 6, 4, 7, 12, 0, 9, 2, 3, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 2 6 true (.side 12 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1077948053907968,[10, 1, 11, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR11LRR : EfficientHigh.check ruleR11LRR boxR11LRR = true := by decide +kernel

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRR boxR11LRR).symm.trans geometryR11LRR) hit)

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 1 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(8610882487532388,9687242798473936),(0,1359848396685639),(11839963420357033,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 3, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (302,623,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(0,1359848396685639),(10763603109415485,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR12L : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(0,1359848396685639),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR12LL : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(0,1359848396685639),(10763603109415485,11839963420357033),(-1359848396685640,0),(2152720621883097,3229080932824645)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] (.branch (2,3) (.branch (2,1) .done (.branch (0,1) (.branch (1,1) (.branch (0,0) .done .done) .done) .done)) .done)

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(0,1359848396685639),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def boxR12LRL : Box := [(0,2358079250676146),(120262041784483484,122030601222490594),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(0,1359848396685639),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

theorem exactR12LRL : native3View.lookup (302,623,3,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,623,3,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(0,2358079250676146),(122030601222490594,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(0,1359848396685639),(10763603109415485,11839963420357033),(-1359848396685640,0),(3229080932824645,4305441243766194)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨11457709041982720,[6, 4, 7, 12, 0, 2, 5, 10, 1, 11]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨39744863763914752,[6, 4, 7, 12, 0, 9, 8, 5, 10, 1, 11]⟩,(.cut 0 6 true (.side 4 true) (.cut 2 6 true (.side 12 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨3146788258579968,[6, 4, 7, 12, 0, 2, 5, 10, 1]⟩,(.cut 0 5 true (.side 4 true) (.cut 2 5 true (.side 12 true) .terminal .terminal) .terminal)⟩,⟨⟨1295752404901120,[11, 6, 4, 7, 12, 0, 9, 2, 5, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 2 6 true (.side 12 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨5761164630455808,[10, 1, 11, 6, 4, 7, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal .terminal)⟩,⟨⟨9573367884185600,[11, 6, 4, 7, 12, 0, 9, 2, 3, 10, 1]⟩,(.cut 1 7 true (.side 4 true) (.cut 2 6 true (.side 12 true) .terminal .terminal) (.cut 1 4 true (.side 10 true) .terminal .terminal))⟩,⟨⟨1077948053907968,[10, 1, 11, 6, 4, 7, 12, 0, 9]⟩,(.cut 0 4 true (.side 1 true) .terminal (.cut 2 5 true (.side 0 true) .terminal .terminal))⟩] .done

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 1 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 8 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(0,2358079250676146),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-4079545190056918,-2719696793371279),(9687242798473936,10763603109415485),(0,1359848396685639),(11839963420357033,12916323731298582),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4, 7]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (302,623,2,0) = some boxR12 := by native_decide

def boxR13 : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(0,7074237752028440),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13L : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(0,3537118876014220),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 3 .terminal)⟩] (.branch (2,3) .done (.branch (0,1) .done .done))

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR13RL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR13RLL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(8610882487532388,9687242798473936),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR13RLL : native3View.lookup (302,630,2,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,630,2,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR13RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 6, 4, 12]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR13RLR : EfficientHigh.check ruleR13RLR boxR13RLR = true := by decide +kernel

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLR boxR13RLR).symm.trans geometryR13RLR) hit)

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 4 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR13RRL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(8610882487532388,9687242798473936),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR13RRL : native3View.lookup (302,630,3,0) = some boxR13RRL := by native_decide

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,630,3,0),boxR13RRL,exactR13RRL,hit⟩

def boxR13RRR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR13RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 5 true (.side 8 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] (.branch (1,1) .done (.branch (2,1) (.branch (0,1) .done .done) .done))

theorem geometryR13RRR : EfficientHigh.check ruleR13RRR boxR13RRR = true := by decide +kernel

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRR boxR13RRR).symm.trans geometryR13RRR) hit)

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 4 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 7 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 2 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (302,630,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,14148475504056880),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14L : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14LL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR14LLL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-3399620991714099,-2719696793371279),(8610882487532388,9687242798473936),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR14LLL : native3View.lookup (302,630,6,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,630,6,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal (.cut 1 4 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 4 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR14LRL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-3399620991714099,-2719696793371279),(8610882487532388,9687242798473936),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR14LRL : native3View.lookup (302,630,7,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,630,7,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(7074237752028440,10611356628042660),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 6, 4]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 4 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 7 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR14RL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR14RLL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-3399620991714099,-2719696793371279),(8610882487532388,9687242798473936),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR14RLL : native3View.lookup (302,630,8,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,630,8,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 4 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR14RRL : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-3399620991714099,-2719696793371279),(8610882487532388,9687242798473936),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR14RRL : native3View.lookup (302,630,9,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,630,9,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(0,1179039625338073),(120262041784483484,123799160660497704),(10611356628042660,14148475504056880),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 11, 6, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 4 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 7 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (302,630,3,0) = some boxR14 := by native_decide

def boxR15 : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(0,7074237752028440),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15L : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(0,3537118876014220),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-2719696793371279,0),(2152720621883097,4305441243766194)]

def boxR15RL : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def boxR15RLL : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(8610882487532388,9687242798473936),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

theorem exactR15RLL : native3View.lookup (302,633,0,0) = some boxR15RLL := by native_decide

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,633,0,0),boxR15RLL,exactR15RLL,hit⟩

def boxR15RLR : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-2719696793371279,-1359848396685640),(2152720621883097,4305441243766194)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4, 12]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 4 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(8610882487532388,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def boxR15RRL : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(8610882487532388,9687242798473936),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

theorem exactR15RRL : native3View.lookup (302,633,1,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(302,633,1,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(0,1179039625338073),(123799160660497704,127336279536511924),(3537118876014220,7074237752028440),(-3399620991714099,-2719696793371279),(9687242798473936,10763603109415485),(1359848396685639,2039772595028458),(8610882487532388,10763603109415485),(-1359848396685640,0),(2152720621883097,4305441243766194)]

def ruleR15RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15RRR : EfficientHigh.check ruleR15RRR boxR15RRR = true := by decide +kernel

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRR boxR15RRR).symm.trans geometryR15RRR) hit)

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 4 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 7 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (302,633,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0302B009
