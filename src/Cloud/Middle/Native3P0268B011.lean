import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0268B011
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(-7479166181771017,-6799241983428197),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def boxR00L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(-7479166181771017,-6799241983428197),(0,2152720621883097),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 5, 1, 6, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(-7479166181771017,-6799241983428197),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 0]⟩,.terminal⟩] (.branch (0,3) (.branch (2,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done) .done)

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 4 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (268,2953,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(-7479166181771017,-6799241983428197),(0,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def boxR01L : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(-7479166181771017,-6799241983428197),(0,2152720621883097),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 1, 4, 7, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(-7479166181771017,-6799241983428197),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 0]⟩,.terminal⟩] (.branch (0,3) (.branch (2,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done) .done)

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (268,2953,2,0) = some boxR01 := by native_decide

def boxR02 : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(-7479166181771017,-6799241983428197),(0,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def boxR02L : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(-7479166181771017,-6799241983428197),(0,2152720621883097),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 3, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,0) (.branch (0,1) .done .done) .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(-7479166181771017,-6799241983428197),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 0]⟩,.terminal⟩] (.branch (0,3) (.branch (2,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (268,2953,3,0) = some boxR02 := by native_decide

def boxR03 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(-7479166181771017,-6799241983428197),(0,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def boxR03L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(-7479166181771017,-6799241983428197),(0,2152720621883097),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(-7479166181771017,-6799241983428197),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 0]⟩,.terminal⟩] (.branch (0,3) (.branch (2,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done) .done)

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 4 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (268,2953,4,0) = some boxR03 := by native_decide

def boxR04 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(-7479166181771017,-6799241983428197),(0,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def boxR04L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(-7479166181771017,-6799241983428197),(0,2152720621883097),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,12379916066049770),(-7479166181771017,-6799241983428197),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 0]⟩,.terminal⟩] (.branch (0,3) (.branch (2,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done) .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 4 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (268,2953,5,0) = some boxR04 := by native_decide

def boxR05 : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(-7479166181771017,-6799241983428197),(0,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def boxR05L : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(-7479166181771017,-6799241983428197),(0,2152720621883097),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 0]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(-7479166181771017,-6799241983428197),(2152720621883097,4305441243766194),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 0]⟩,.terminal⟩] (.branch (0,3) (.branch (2,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done) .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 4 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (268,2953,6,0) = some boxR05 := by native_decide

def boxR06 : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(-7479166181771017,-6799241983428197),(0,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def boxR06L : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(-7479166181771017,-6799241983428197),(0,2152720621883097),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 3, 1, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,12379916066049770),(-7479166181771017,-6799241983428197),(2152720621883097,4305441243766194),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 1, 4, 0]⟩,.terminal⟩] (.branch (0,3) (.branch (2,3) (.branch (2,0) .done (.branch (2,1) .done .done)) .done) .done)

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (268,2953,7,0) = some boxR06 := by native_decide

def boxR07 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def boxR07L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def boxR07LL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 6, 4, 7, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 3 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def boxR07RL : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 8, 5, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 6, 4, 0]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 6 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 5 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (268,2962,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def boxR08L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(6458161865649291,7534522176590839),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 2, 10, 1, 4, 7, 0]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (268,2970,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def boxR09L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-10878787173485114,-8159090380113836),(4305441243766194,6458161865649291),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 7, 0]⟩,(.cut 1 4 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def boxR09RL : Box := [(11790396253380733,14148475504056880),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def boxR09RLL : Box := [(11790396253380733,14148475504056880),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-10878787173485114,-9518938776799475),(6458161865649291,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 7, 0]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(11790396253380733,14148475504056880),(127336279536511924,130873398412526144),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-9518938776799475,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

theorem exactR09RLR : native3View.lookup (268,2971,0,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,2971,0,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 5 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(11790396253380733,14148475504056880),(130873398412526144,134410517288540364),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-10878787173485114,-8159090380113836),(6458161865649291,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 4, 7, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 1 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (268,2971,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def boxR10L : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-8159090380113836,-5439393586742557),(4305441243766194,6458161865649291),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(11790396253380733,14148475504056880),(127336279536511924,134410517288540364),(10611356628042660,14148475504056880),(-6799241983428197,-5439393586742557),(7534522176590839,8610882487532388),(-8159090380113836,-5439393586742557),(6458161865649291,8610882487532388),(-5439393586742557,-4759469388399738),(-538180155470775,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 7, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (268,2971,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,0),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR11L : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR11LL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def boxR11LLL : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,-2719696793371279),(-1076360310941549,0)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨17648703496299008,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨43947220015197184,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨10461670526431744,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩] (.branch (2,1) .done .done)

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-2719696793371279,0),(-1076360310941549,0)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (2,0) (.branch (1,3) (.branch (1,0) .done (.branch (0,0) .done .done)) .done) .done) .done))

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 7 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-5439393586742557,-2719696793371279),(4305441243766194,6458161865649291),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 1 4 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 5 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(11790396253380733,14148475504056880),(134410517288540364,141484755040568805),(10611356628042660,14148475504056880),(-2719696793371279,0),(4305441243766194,6458161865649291),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-1076360310941549,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨17648703496299008,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨43947220015197184,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨10461670526431744,[0, 2, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (268,2978,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR12L : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR12LL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR12LLL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR12LLL : native3View.lookup (268,3042,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3042,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR12LLR : native3View.lookup (268,3042,1,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3042,1,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 3 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (2,1) .done .done))

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 2 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR12RL : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR12RLL : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR12RLL : native3View.lookup (268,3042,2,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3042,2,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR12RLR : native3View.lookup (268,3042,3,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3042,3,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 3 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR12RRL : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-10878787173485114,-8159090380113836),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR12RRL : native3View.lookup (268,3042,4,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3042,4,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-8159090380113836,-5439393586742557),(0,4305441243766194),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR12RRR : native3View.lookup (268,3042,5,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3042,5,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 3 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 2 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 1 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (268,3042,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13L : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13RL : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def boxR13RLL : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR13RLL : native3View.lookup (268,3042,6,0) = some boxR13RLL := by native_decide

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3042,6,0),boxR13RLL,exactR13RLL,hit⟩

def boxR13RLR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR13RLR : native3View.lookup (268,3042,7,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3042,7,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 3 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(0,4305441243766194),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 2 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (268,3042,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14L : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14LL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14LLL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR14LLL : native3View.lookup (268,3042,8,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3042,8,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR14LLR : native3View.lookup (268,3042,9,0) = some boxR14LLR := by native_decide

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3042,9,0),boxR14LLR,exactR14LLR,hit⟩

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 3 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 2 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14RL : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def boxR14RLL : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR14RLL : native3View.lookup (268,3042,10,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3042,10,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,21222713256085320),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 11, 6, 4, 7]⟩,(.cut 0 5 true (.side 9 true) (.cut 0 2 true (.side 9 true) .terminal .terminal) .terminal)⟩] (.branch (2,1) .done (.branch (2,0) .done .done))

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 3 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(21222713256085320,28296951008113761),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (268,3042,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(16506554754733027,18864634005409174),(127336279536511924,141484755040568805),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15L : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15LL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def boxR15LLL : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-10878787173485114,-8159090380113836),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR15LLL : native3View.lookup (268,3042,11,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3042,11,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(14148475504056880,21222713256085320),(-8159090380113836,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR15LLR : native3View.lookup (268,3042,12,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(268,3042,12,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 3 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(16506554754733027,18864634005409174),(127336279536511924,134410517288540364),(21222713256085320,28296951008113761),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 2 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(16506554754733027,18864634005409174),(134410517288540364,141484755040568805),(14148475504056880,28296951008113761),(-10878787173485114,-5439393586742557),(4305441243766194,8610882487532388),(-5439393586742557,0),(4305441243766194,8610882487532388),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 1, 6, 4]⟩,.terminal⟩] (.branch (1,0) (.branch (0,1) (.branch (0,0) .done .done) .done) .done)

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (268,3042,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0268B011
