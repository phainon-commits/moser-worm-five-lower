import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B619
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-8610882487532389),(-11558711371827934,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-8610882487532389),(-11558711371827934,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨15710397530594816,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨48082833660994304,[6, 2, 7, 1, 5, 0]⟩,.terminal⟩,⟨⟨8264362846338816,[6, 2, 7, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-8610882487532389),(-11558711371827934,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00RL : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-10763603109415486,-8610882487532389),(-11558711371827934,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-8610882487532389),(-11558711371827934,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00RRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-8610882487532389),(-11558711371827934,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR00RRL : native3View.lookup (768,34202,0,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34202,0,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-8610882487532389),(-11558711371827934,-10878787173485114),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR00RRR : native3View.lookup (768,34202,1,0) = some boxR00RRR := by native_decide

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34202,1,0),boxR00RRR,exactR00RRR,hit⟩

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 7 hit with left | right
  · exact areaR00RRL p w left
  · exact areaR00RRR p w right

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 2 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 1 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,34202,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(339563412097365133,346637649849393573),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(-10763603109415486,-8610882487532389),(-11558711371827934,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01L : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(-10763603109415486,-8610882487532389),(-11558711371827934,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨15710397530594816,[2, 1, 3, 4, 0, 6]⟩,.terminal⟩,⟨⟨48082833660994304,[6, 2, 7, 1, 5, 0]⟩,.terminal⟩,⟨⟨8264362846338816,[6, 2, 7, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-9518938776799475,-8839014578456656),(-10763603109415486,-8610882487532389),(-11558711371827934,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01RL : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(-10763603109415486,-8610882487532389),(-11558711371827934,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01RLL : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(-10763603109415486,-8610882487532389),(-11558711371827934,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR01RLL : native3View.lookup (768,34202,3,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34202,3,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,10611356628042660),(-9518938776799475,-8839014578456656),(-10763603109415486,-8610882487532389),(-11558711371827934,-10878787173485114),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR01RLR : native3View.lookup (768,34202,4,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34202,4,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 7 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-9518938776799475,-8839014578456656),(-10763603109415486,-8610882487532389),(-11558711371827934,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR01RRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-9518938776799475,-8839014578456656),(-10763603109415486,-8610882487532389),(-11558711371827934,-10878787173485114),(-11839963420357035,-11301783264886261),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(10611356628042660,14148475504056880),(-9518938776799475,-8839014578456656),(-10763603109415486,-8610882487532389),(-11558711371827934,-10878787173485114),(-11839963420357035,-11301783264886261),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR01RRR : native3View.lookup (768,34202,5,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34202,5,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 7 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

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

theorem source_R01 : hybridView.lookup (768,34202,3,0) = some boxR01 := by native_decide

def boxR02 : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR02L : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,3537118876014220),(-9518938776799475,-8839014578456656),(-10763603109415486,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(3537118876014220,7074237752028440),(-9518938776799475,-8839014578456656),(-10763603109415486,-8610882487532389),(-11558711371827934,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨19172996971526912,[2, 1, 11, 5, 12, 0, 9, 6]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨16512302752152320,[6, 2, 7, 10, 1, 5, 12, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨16467527752098560,[4, 0, 9, 6, 2, 10, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16395807757034240,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩,⟨⟨3508958805115904,[12, 0, 9, 6, 2, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,34203,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR03LLL : native3View.lookup (768,34206,3,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34206,3,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR03LLR : native3View.lookup (768,34206,4,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34206,4,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 7 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11]⟩,(.rotate 4 .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (2,0) .done (.branch (0,1) .done .done)) .done) .done)

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 2 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03RLL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR03RLL : native3View.lookup (768,34206,5,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34206,5,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR03RLR : native3View.lookup (768,34206,6,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34206,6,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 7 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR03RRL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-12916323731298583,-11839963420357035),(-12238635570170754,-10878787173485114),(-12916323731298583,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR03RRR : native3View.lookup (768,34206,7,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34206,7,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 7 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 1 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,34206,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR04RL : EfficientHigh.check ruleR04RL boxR04RL = true := by decide +kernel

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RL boxR04RL).symm.trans geometryR04RL) hit)

def boxR04RR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04RRL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12916323731298583,-12378143575827809),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12916323731298583,-12378143575827809),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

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
  rcases closedChildren_cover (nativeCoord p) boxR04 1 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,34208,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1]⟩,.terminal⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12916323731298583,-12378143575827809),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR05RLL : native3View.lookup (768,34208,0,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34208,0,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12916323731298583,-12378143575827809),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR05RLR : native3View.lookup (768,34208,1,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34208,1,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12916323731298583,-12378143575827809),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 2 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 1 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,34208,1,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 0]⟩,.terminal⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 12, 0]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def boxR06RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4]⟩,(.rotate 1 .terminal)⟩] (.branch (0,3) .done .done)

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR06RLR : native3View.lookup (768,34210,0,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34210,0,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 0 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (2,0) .done .done) .done)

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 8 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 7 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (768,34210,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def boxR07LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

theorem exactR07LLL : native3View.lookup (768,34210,1,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34210,1,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

theorem exactR07LLR : native3View.lookup (768,34210,2,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34210,2,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 0 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def boxR07LRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR07LRR : native3View.lookup (768,34210,3,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34210,3,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 0 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR07RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def boxR07RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

theorem exactR07RLL : native3View.lookup (768,34210,4,0) = some boxR07RLL := by native_decide

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34210,4,0),boxR07RLL,exactR07RLL,hit⟩

def boxR07RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

theorem exactR07RLR : native3View.lookup (768,34210,5,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34210,5,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 0 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def boxR07RRL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR07RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RRL : EfficientHigh.check ruleR07RRL boxR07RRL = true := by decide +kernel

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRL boxR07RRL).symm.trans geometryR07RRL) hit)

def boxR07RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR07RRR : native3View.lookup (768,34210,6,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34210,6,0),boxR07RRR,exactR07RRR,hit⟩

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 0 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 8 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,34210,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def boxR08LLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

def ruleR08LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR08LLR : EfficientHigh.check ruleR08LLR boxR08LLR = true := by decide +kernel

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLR boxR08LLR).symm.trans geometryR08LLR) hit)

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 0 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR08RL : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def boxR08RLL : Box := [(70742377520284405,73100456770960552),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

theorem exactR08RLL : native3View.lookup (768,34210,7,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34210,7,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

theorem exactR08RLR : native3View.lookup (768,34210,8,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34210,8,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 0 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(70742377520284405,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 8 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,34210,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR09RLL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

theorem exactR09RLL : native3View.lookup (768,34212,0,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34212,0,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 12, 0]⟩,.terminal⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 8 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09RRL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR09RRL : native3View.lookup (768,34212,1,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34212,1,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR09RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 12]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR09RRR : EfficientHigh.check ruleR09RRR boxR09RRR = true := by decide +kernel

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRR boxR09RRR).symm.trans geometryR09RRR) hit)

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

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

theorem source_R09 : hybridView.lookup (768,34212,0,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(0,3537118876014220),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR10RRL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 8 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 7 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 2 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,34212,1,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def boxR11LLL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-5439393586742557,-4079545190056918),(-4305441243766195,-3229080932824647)]

def ruleR11LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 0]⟩,.terminal⟩] .done

theorem geometryR11LLL : EfficientHigh.check ruleR11LLL boxR11LLL = true := by decide +kernel

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLL boxR11LLL).symm.trans geometryR11LLL) hit)

def boxR11LLR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-5439393586742557,-4079545190056918),(-3229080932824647,-2152720621883098)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 6, 2, 1, 11, 12, 0]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 8 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11LRL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR11LRL : native3View.lookup (768,34212,2,0) = some boxR11LRL := by native_decide

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34212,2,0),boxR11LRL,exactR11LRL,hit⟩

def boxR11LRR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

theorem exactR11LRR : native3View.lookup (768,34212,3,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34212,3,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 8 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 7 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,34212,2,0) = some boxR11 := by native_decide

def boxR12 : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

theorem exactR12LLL : native3View.lookup (768,34212,4,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34212,4,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

theorem exactR12LLR : native3View.lookup (768,34212,5,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34212,5,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 8 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR12LRL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

theorem exactR12LRL : native3View.lookup (768,34212,6,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34212,6,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

theorem exactR12LRR : native3View.lookup (768,34212,7,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34212,7,0),boxR12LRR,exactR12LRR,hit⟩

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 8 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 7 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR12RLL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

theorem exactR12RLL : native3View.lookup (768,34212,8,0) = some boxR12RLL := by native_decide

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34212,8,0),boxR12RLL,exactR12RLL,hit⟩

def boxR12RLR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 11]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 8 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR12RRL : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

theorem exactR12RRL : native3View.lookup (768,34212,9,0) = some boxR12RRL := by native_decide

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34212,9,0),boxR12RRL,exactR12RRL,hit⟩

def boxR12RRR : Box := [(70742377520284405,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-10878787173485114,-9518938776799475),(-11301783264886261,-10763603109415486),(-12238635570170754,-10878787173485114),(-12378143575827809,-11839963420357035),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR12RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR12RRR : EfficientHigh.check ruleR12RRR boxR12RRR = true := by decide +kernel

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRR boxR12RRR).symm.trans geometryR12RRR) hit)

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 7 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,34212,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (0,1) .done .done)))

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-12916323731298583,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (768,34217,0,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34217,0,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 7 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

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

theorem source_R13 : hybridView.lookup (768,34217,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(7074237752028440,14148475504056880),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14RL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR14RLL : native3View.lookup (768,34217,1,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34217,1,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(7074237752028440,10611356628042660),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-12916323731298583,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR14RLR : native3View.lookup (768,34217,2,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34217,2,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 7 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(10611356628042660,14148475504056880),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-12238635570170754,-11558711371827934),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] (.branch (2,1) .done .done)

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

theorem source_R14 : hybridView.lookup (768,34217,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,75458536021636699),(346637649849393573,353711887601422013),(0,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(73100456770960552,75458536021636699),(346637649849393573,350174768725407793),(0,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[6, 2, 7, 1, 3, 4, 0]⟩,.terminal⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(0,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(0,3537118876014220),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12]⟩,.terminal⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15RRL : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 3, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 10 true) .terminal .terminal))⟩] (.branch (2,3) .done (.branch (1,1) .done (.branch (0,1) (.branch (0,3) .done .done) .done)))

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(73100456770960552,75458536021636699),(350174768725407793,353711887601422013),(3537118876014220,7074237752028440),(-10878787173485114,-10198862975142295),(-9687242798473938,-8610882487532389),(-11558711371827934,-10878787173485114),(-12916323731298583,-11839963420357035),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR15RRR : native3View.lookup (768,34224,0,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,34224,0,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 7 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 2 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 1 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,34224,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B619
