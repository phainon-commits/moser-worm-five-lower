import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0577B002
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]

def boxR00L : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]

def boxR00LL : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]

def boxR00LLL : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00LLL : FullHigh.Rule := .corner [⟨⟨12600756999578368,[1, 5, 12, 0, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17930758785577472,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6090978251125248,[0, 2, 1, 5]⟩,.terminal⟩,⟨⟨9711192140958976,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨14706238748600576,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨2064485658438912,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4609179047933184,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨4344004405715200,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LLL : EfficientHigh.check ruleR00LLL boxR00LLL = true := by decide +kernel

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLL boxR00LLL).symm.trans geometryR00LLL) hit)

def boxR00LLR : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR00LLR : native3View.lookup (577,218,5,0) = some boxR00LLR := by native_decide

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,218,5,0),boxR00LLR,exactR00LLR,hit⟩

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 8 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-2152720621883098,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨12600756999578368,[1, 5, 12, 0, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17930758785577472,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6090978251125248,[0, 2, 1, 5]⟩,.terminal⟩,⟨⟨9711192140958976,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨14706238748600576,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨2064485658438912,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4609179047933184,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨4344004405715200,[0, 2, 1, 4]⟩,.terminal⟩] (.branch (2,0) .done (.branch (1,3) .done (.branch (2,1) .done .done)))

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 4 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨12600756999578368,[1, 5, 12, 0, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17930758785577472,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6090978251125248,[0, 2, 1, 5]⟩,.terminal⟩,⟨⟨9711192140958976,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨14706238748600576,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨2064485658438912,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4609179047933184,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨4344004405715200,[0, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (577,218,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01L : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 7, 2, 1, 3, 4, 5, 12]⟩,(.cut 1 6 true (.side 6 true) (.cut 1 4 true (.side 7 true) .terminal .terminal) (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (0,1) (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done) .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,66026219018932111),(309497901651244261,311266461089251372),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨12600756999578368,[1, 5, 12, 0, 6, 7]⟩,(.cut 1 4 true (.side 12 true) .terminal .terminal)⟩,⟨⟨17930758785577472,[1, 5, 12, 0, 9, 7]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨6090978251125248,[0, 2, 1, 5]⟩,.terminal⟩,⟨⟨9711192140958976,[0, 6, 7, 1, 5]⟩,.terminal⟩,⟨⟨14706238748600576,[0, 2, 1, 3, 4]⟩,.terminal⟩,⟨⟨2064485658438912,[0, 9, 2, 10, 1, 3, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4609179047933184,[0, 2, 7, 1, 5]⟩,.terminal⟩,⟨⟨4344004405715200,[0, 2, 1, 4]⟩,.terminal⟩] (.branch (2,0) .done (.branch (1,3) .done (.branch (0,3) .done (.branch (2,3) .done .done))))

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (577,218,6,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 5]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR02RL : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR02RR : FullHigh.Rule := .corner [⟨⟨68921534597361408,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨3136059440566528,[5, 0, 9, 2, 10, 1]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) .done .done)))

theorem geometryR02RR : EfficientHigh.check ruleR02RR boxR02RR = true := by decide +kernel

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RR boxR02RR).symm.trans geometryR02RR) hit)

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 4 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (577,262,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR03LL : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(0,1359848396685639),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR03LR : FullHigh.Rule := .corner [⟨⟨68921534597361408,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨3136059440566528,[5, 0, 9, 2, 10, 1]⟩,.terminal⟩] (.branch (2,1) .done (.branch (0,3) .done (.branch (2,3) .done .done)))

theorem geometryR03LR : EfficientHigh.check ruleR03LR boxR03LR = true := by decide +kernel

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LR boxR03LR).symm.trans geometryR03LR) hit)

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 4 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(61310060517579817,66026219018932111),(318340698841279812,325414936593308252),(7074237752028440,10611356628042660),(0,1359848396685639),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 7, 1, 5]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (577,262,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 7, 1, 4, 12]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04RLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR04RLL : native3View.lookup (577,281,0,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,281,0,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] (.branch (1,1) .done (.branch (0,1) .done .done))

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 5 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 4, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 1 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (577,281,0,0) = some boxR04 := by native_decide

def boxR05 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR05L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR05LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR05LLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR05LLR : native3View.lookup (577,287,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 5 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR05LRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR05LRR : native3View.lookup (577,287,1,0) = some boxR05LRR := by native_decide

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,1,0),boxR05LRR,exactR05LRR,hit⟩

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 5 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 1 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR05RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR05RRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR05RRR : native3View.lookup (577,287,2,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,2,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 5 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 1 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (577,287,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06LLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR06LLR : native3View.lookup (577,287,3,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,3,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 5 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06LRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR06LRR : native3View.lookup (577,287,4,0) = some boxR06LRR := by native_decide

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,4,0),boxR06LRR,exactR06LRR,hit⟩

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 5 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 1 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06RLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (0,0) (.branch (1,0) .done (.branch (2,3) .done (.branch (2,0) (.branch (1,1) .done (.branch (0,1) .done .done)) .done))) .done))

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR06RLR : native3View.lookup (577,287,5,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,5,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 5 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06RRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-10878787173485114,-8159090380113836),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR06RRR : native3View.lookup (577,287,6,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,6,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 5 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 1 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (577,287,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR07L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR07LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR07LLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR07LLL : native3View.lookup (577,287,7,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,7,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR07LLR : native3View.lookup (577,287,8,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,8,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 5 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR07LRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR07LRL : native3View.lookup (577,287,9,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,9,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR07LRR : native3View.lookup (577,287,10,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,10,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 5 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR07RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR07RRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR07RRL : native3View.lookup (577,287,11,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,11,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 8, 5]⟩,.terminal⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 5 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 1 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (577,287,2,0) = some boxR07 := by native_decide

def boxR08 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08LLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR08LLL : native3View.lookup (577,287,12,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,12,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR08LLR : native3View.lookup (577,287,13,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,13,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 5 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08LRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR08LRL : native3View.lookup (577,287,14,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,14,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR08LRR : native3View.lookup (577,287,15,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,15,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 5 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08RLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR08RLL : native3View.lookup (577,287,16,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,16,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR08RLR : native3View.lookup (577,287,17,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,17,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 5 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08RRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-5439393586742557,-2719696793371279),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR08RRL : native3View.lookup (577,287,18,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,18,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR08RRR : native3View.lookup (577,287,19,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,19,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 5 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 1 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (577,287,3,0) = some boxR08 := by native_decide

def boxR09 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09LLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR09LLL : native3View.lookup (577,287,20,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,20,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 3 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09LRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR09LRL : native3View.lookup (577,287,21,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,21,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 4, 5, 12]⟩,(.cut 2 6 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 3 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09RRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,8159090380113834),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR09RRL : native3View.lookup (577,287,22,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,22,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,10878787173485113),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR09RRR : native3View.lookup (577,287,23,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,23,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 3 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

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

theorem source_R09 : hybridView.lookup (577,287,4,0) = some boxR09 := by native_decide

def boxR10 : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR10L : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR10LL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR10LLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR10LLL : native3View.lookup (577,287,24,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,24,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 1, 3, 4, 5, 12]⟩,(.cut 1 5 true (.side 6 true) .terminal (.cut 3 5 true (.side 0 true) .terminal .terminal))⟩] (.branch (1,0) .done (.branch (0,1) .done .done))

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 3 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

def boxR10LRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR10LRL : native3View.lookup (577,287,25,0) = some boxR10LRL := by native_decide

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,25,0),boxR10LRL,exactR10LRL,hit⟩

def boxR10LRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR10LRR : native3View.lookup (577,287,26,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,26,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 3 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 1 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(56593902016227524,58951981266903670),(325414936593308252,339563412097365133),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR10RL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR10RLL : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR10RLL : native3View.lookup (577,287,27,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,27,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(56593902016227524,58951981266903670),(325414936593308252,332489174345336692),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR10RLR : native3View.lookup (577,287,28,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,28,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 3 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

def boxR10RRL : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(5439393586742556,8159090380113834),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR10RRL : native3View.lookup (577,287,29,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,29,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(56593902016227524,58951981266903670),(332489174345336692,339563412097365133),(0,7074237752028440),(8159090380113834,10878787173485113),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR10RRR : native3View.lookup (577,287,30,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,287,30,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 3 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 1 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (577,287,5,0) = some boxR10 := by native_decide

def boxR11 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]

def boxR11L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]

def boxR11LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]

def boxR11LLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]

theorem exactR11LLL : native3View.lookup (577,289,4,0) = some boxR11LLL := by native_decide

theorem areaR11LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,289,4,0),boxR11LLL,exactR11LLL,hit⟩

def boxR11LLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]

def ruleR11LLR : FullHigh.Rule := .corner [⟨⟨20811101567288320,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨18416448889843968,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨32830043580795648,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR11LLR : EfficientHigh.check ruleR11LLR boxR11LLR = true := by decide +kernel

theorem areaR11LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LLR boxR11LLR).symm.trans geometryR11LLR) hit)

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LL 4 hit with left | right
  · exact areaR11LLL p w left
  · exact areaR11LLR p w right

def boxR11LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 4, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (1,0) .done (.branch (2,1) .done .done))

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 3 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]

def boxR11RL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]

def boxR11RLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]

theorem exactR11RLL : native3View.lookup (577,289,5,0) = some boxR11RLL := by native_decide

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,289,5,0),boxR11RLL,exactR11RLL,hit⟩

def boxR11RLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨20811101567288320,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨18416448889843968,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨32830043580795648,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 4 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]

def boxR11RRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(2719696793371278,5439393586742556),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]

theorem exactR11RRL : native3View.lookup (577,289,6,0) = some boxR11RRL := by native_decide

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,289,6,0),boxR11RRL,exactR11RRL,hit⟩

def boxR11RRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(2719696793371278,5439393586742556),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-3229080932824647,-2152720621883098)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨20811101567288320,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩,⟨⟨18416448889843968,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨32830043580795648,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 4 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 5 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (577,289,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,0),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]

def boxR12L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]

def boxR12LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,336026293221350912),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]

def ruleR12LL : FullHigh.Rule := .corner [⟨⟨4309631771040000,[2, 1, 3, 4, 12, 0]⟩,.terminal⟩,⟨⟨9395054510052608,[0, 2, 1, 3, 5]⟩,.terminal⟩,⟨⟨14364165563796480,[0, 2, 1, 4, 5]⟩,.terminal⟩,⟨⟨16492226019355392,[0, 9, 2, 1, 4]⟩,.terminal⟩,⟨⟨25850314955742720,[1, 4, 12, 0, 6, 2]⟩,.terminal⟩,⟨⟨1646201217940736,[4, 0, 9, 2, 10, 1]⟩,.terminal⟩] (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done (.branch (2,0) .done (.branch (1,3) .done (.branch (0,1) .done .done))))) .done)

theorem geometryR12LL : EfficientHigh.check ruleR12LL boxR12LL = true := by decide +kernel

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LL boxR12LL).symm.trans geometryR12LL) hit)

def boxR12LR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]

def boxR12LRL : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(0,3537118876014220),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]

def ruleR12LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4, 5, 12]⟩,(.cut 0 4 true (.side 6 true) .terminal (.cut 1 4 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR12LRL : EfficientHigh.check ruleR12LRL boxR12LRL = true := by decide +kernel

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRL boxR12LRL).symm.trans geometryR12LRL) hit)

def boxR12LRR : Box := [(58951981266903670,61310060517579817),(336026293221350912,339563412097365133),(3537118876014220,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-4305441243766195,-2152720621883098),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]

def ruleR12LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 8, 4, 5]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR12LRR : EfficientHigh.check ruleR12LRR boxR12LRR = true := by decide +kernel

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LRR boxR12LRR).symm.trans geometryR12LRR) hit)

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LR 2 hit with left | right
  · exact areaR12LRL p w left
  · exact areaR12LRR p w right

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 1 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,7074237752028440),(0,2719696793371278),(-4305441243766195,-2152720621883098),(-8159090380113836,-5439393586742557),(-2152720621883098,0),(-2039772595028460,-1359848396685640),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 8, 5]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (577,295,3,0) = some boxR12 := by native_decide

def boxR13 : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR13L : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR13LL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR13LLL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR13LLL : native3View.lookup (577,297,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,297,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 5, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 4 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨45217314318635520,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨26840279719292416,[4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (577,297,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR14L : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR14LL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR14LLL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR14LLL : native3View.lookup (577,297,1,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,297,1,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 10, 1, 5, 12]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR14LRL : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR14LRL : native3View.lookup (577,297,2,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,297,2,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-2719696793371279,0),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR14LRR : native3View.lookup (577,297,3,0) = some boxR14LRR := by native_decide

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,297,3,0),boxR14LRR,exactR14LRR,hit⟩

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 6 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 4 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(58951981266903670,61310060517579817),(325414936593308252,332489174345336692),(0,3537118876014220),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-2719696793371279,0),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨45217314318635520,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨26840279719292416,[4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (577,297,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(0,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR15L : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR15LL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR15LLL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR15LLL : native3View.lookup (577,297,4,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,297,4,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(0,2719696793371278),(-8610882487532389,-6458161865649292),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR15LLR : native3View.lookup (577,297,5,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,297,5,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def boxR15LRL : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 4, 12]⟩,(.cut 0 5 true (.side 9 true) (.cut 2 5 true (.side 2 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(0,2719696793371278),(-6458161865649292,-4305441243766195),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

theorem exactR15LRR : native3View.lookup (577,297,6,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(577,297,6,0),boxR15LRR,exactR15LRR,hit⟩

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 6 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 4 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(58951981266903670,61310060517579817),(332489174345336692,339563412097365133),(0,3537118876014220),(2719696793371278,5439393586742556),(-8610882487532389,-4305441243766195),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195),(-2719696793371279,-1359848396685640),(-2152720621883098,-1076360310941549)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨45217314318635520,[1, 4, 12, 0, 9, 2]⟩,.terminal⟩,⟨⟨26840279719292416,[4, 12, 0, 9, 2, 10, 1]⟩,(.cut 0 3 true (.side 12 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (577,297,2,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0577B002
