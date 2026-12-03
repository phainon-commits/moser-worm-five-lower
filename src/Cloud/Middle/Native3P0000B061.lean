import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0000B061
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,0)]

def boxR00L : Box := [(73100456770960552,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(73100456770960552,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def boxR00RL : Box := [(73100456770960552,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 6, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(73100456770960552,75458536021636699),(38908307636156421,42445426512170641),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-8610882487532389,-7534522176590841),(-9518938776799475,-8159090380113836),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨48478467590108416,[4, 0, 5, 6, 1, 7]⟩,.terminal⟩,⟨⟨23579126447819520,[0, 5, 1, 7, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (0,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (1,1) .done .done)) .done)) .done)

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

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

theorem source_R00 : hybridView.lookup (0,11997,2,0) = some boxR00 := by native_decide

def boxR01 : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01L : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨55305600613753088,[0, 5, 6, 1, 7]⟩,.terminal⟩,⟨⟨16751993424174848,[0, 2, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01RL : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01RLL : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR01RLL : FullHigh.Rule := .corner [⟨⟨55305600613753088,[0, 5, 6, 1, 7]⟩,.terminal⟩,⟨⟨16751993424174848,[0, 2, 1, 7, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (0,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done)))

theorem geometryR01RLL : EfficientHigh.check ruleR01RLL boxR01RLL = true := by decide +kernel

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLL boxR01RLL).symm.trans geometryR01RLL) hit)

def boxR01RLR : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR01RLR : native3View.lookup (0,12006,0,0) = some boxR01RLR := by native_decide

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,12006,0,0),boxR01RLR,exactR01RLR,hit⟩

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01RRL : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨55305600613753088,[0, 5, 6, 1, 7]⟩,.terminal⟩,⟨⟨16751993424174848,[0, 2, 1, 7, 4]⟩,.terminal⟩] (.branch (0,1) .done (.branch (0,3) .done (.branch (1,0) (.branch (0,0) .done (.branch (1,3) .done .done)) .done)))

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR01RRR : native3View.lookup (0,12006,1,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,12006,1,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 3 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 2 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 4 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (0,12006,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02L : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02RL : Box := [(66026219018932111,75458536021636699),(28296951008113761,35371188760142201),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02RLL : Box := [(66026219018932111,75458536021636699),(28296951008113761,35371188760142201),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR02RLL : native3View.lookup (0,12008,0,0) = some boxR02RLL := by native_decide

theorem areaR02RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,12008,0,0),boxR02RLL,exactR02RLL,hit⟩

def boxR02RLR : Box := [(66026219018932111,75458536021636699),(28296951008113761,35371188760142201),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR02RLR : native3View.lookup (0,12008,1,0) = some boxR02RLR := by native_decide

theorem areaR02RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,12008,1,0),boxR02RLR,exactR02RLR,hit⟩

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RL 2 hit with left | right
  · exact areaR02RLL p w left
  · exact areaR02RLR p w right

def boxR02RR : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def boxR02RRL : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR02RRL : native3View.lookup (0,12008,2,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,12008,2,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR02RRR : native3View.lookup (0,12008,3,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,12008,3,0),boxR02RRR,exactR02RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR02 4 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (0,12008,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR03L : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 10, 1, 7, 4]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03RL : Box := [(66026219018932111,75458536021636699),(28296951008113761,35371188760142201),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def boxR03RRL : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR03RRL : native3View.lookup (0,12013,0,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,12013,0,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR03RRR : native3View.lookup (0,12013,1,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,12013,1,0),boxR03RRR,exactR03RRR,hit⟩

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

theorem source_R03 : hybridView.lookup (0,12013,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR04L : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 5, 6, 1, 11, 7]⟩,(.cut 1 5 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 0, 9, 2, 5, 6, 1, 11]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (0,12013,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-8610882487532389,0)]

def boxR05L : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 1, 11, 7, 4]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05RL : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def boxR05RLL : Box := [(66026219018932111,75458536021636699),(28296951008113761,35371188760142201),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] (.branch (0,1) (.branch (2,3) (.branch (2,1) .done .done) .done) .done)

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(14148475504056880,21222713256085320),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR05RLR : native3View.lookup (0,12013,2,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,12013,2,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 1 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(21222713256085320,28296951008113761),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-6799241983428197,-5439393586742557),(-11839963420357035,-10763603109415486),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 6, 1, 11, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR05 8 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (0,12013,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]

def boxR06L : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-8159090380113836,-6799241983428197),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨23266050306066944,[0, 2, 1, 7, 4]⟩,.terminal⟩,⟨⟨44339418714954496,[0, 5, 6, 1, 7]⟩,.terminal⟩,⟨⟨4452125016906496,[0, 5, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]

def boxR06RL : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]

def boxR06RLL : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(0,7074237752028440),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR06RLL : native3View.lookup (0,12015,0,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,12015,0,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(0,7074237752028440),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR06RLR : native3View.lookup (0,12015,1,0) = some boxR06RLR := by native_decide

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,12015,1,0),boxR06RLR,exactR06RLR,hit⟩

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 3 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]

def boxR06RRL : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-13598483966856393),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 7, 4]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-13598483966856393,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR06RRR : native3View.lookup (0,12015,2,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,12015,2,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 3 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 4 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (0,12015,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]

def boxR07L : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨47913211053934848,[0, 5, 6, 1, 7]⟩,.terminal⟩,⟨⟨11105685049924096,[0, 2, 1, 7, 4]⟩,.terminal⟩,⟨⟨13038697934068992,[0, 2, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(66026219018932111,75458536021636699),(28296951008113761,42445426512170641),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]

def boxR07RL : Box := [(66026219018932111,75458536021636699),(28296951008113761,35371188760142201),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨47913211053934848,[0, 5, 6, 1, 7]⟩,.terminal⟩,⟨⟨11105685049924096,[0, 2, 1, 7, 4]⟩,.terminal⟩,⟨⟨13038697934068992,[0, 2, 6, 1, 7]⟩,.terminal⟩] (.branch (0,1) .done .done)

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(0,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]

def boxR07RRL : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(0,7074237752028440),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR07RRL : native3View.lookup (0,12016,0,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,12016,0,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(66026219018932111,75458536021636699),(35371188760142201,42445426512170641),(7074237752028440,14148475504056880),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-10763603109415486,-9687242798473938),(-5439393586742557,0),(-4305441243766195,0)]

theorem exactR07RRR : native3View.lookup (0,12016,1,0) = some boxR07RRR := by native_decide

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,12016,1,0),boxR07RRR,exactR07RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR07 4 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (0,12016,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08L : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08LL : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08LLL : Box := [(66026219018932111,75458536021636699),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨68991757281586176,[5, 6, 1, 7, 8, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3065836756341760,[0, 5, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(66026219018932111,75458536021636699),(21222713256085320,28296951008113761),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR08LLR : native3View.lookup (0,12226,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,12226,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 1 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08LRL : Box := [(66026219018932111,75458536021636699),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨68991757281586176,[5, 6, 1, 7, 8, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3065836756341760,[0, 5, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(66026219018932111,75458536021636699),(21222713256085320,28296951008113761),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR08LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR08LRR : EfficientHigh.check ruleR08LRR boxR08LRR = true := by decide +kernel

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRR boxR08LRR).symm.trans geometryR08LRR) hit)

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 1 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 6 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08RL : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08RLL : Box := [(66026219018932111,75458536021636699),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨68991757281586176,[5, 6, 1, 7, 8, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3065836756341760,[0, 5, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(66026219018932111,75458536021636699),(21222713256085320,28296951008113761),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR08RLR : native3View.lookup (0,12226,1,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,12226,1,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 1 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08RRL : Box := [(66026219018932111,75458536021636699),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR08RRL : FullHigh.Rule := .corner [⟨⟨68991757281586176,[5, 6, 1, 7, 8, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3065836756341760,[0, 5, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR08RRL : EfficientHigh.check ruleR08RRL boxR08RRL = true := by decide +kernel

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RRL boxR08RRL).symm.trans geometryR08RRL) hit)

def boxR08RRR : Box := [(66026219018932111,75458536021636699),(21222713256085320,28296951008113761),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR08RRR : native3View.lookup (0,12226,2,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,12226,2,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 1 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 6 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 4 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (0,12226,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09L : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09LL : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 6, 1]⟩,.terminal⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09LRL : Box := [(66026219018932111,75458536021636699),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR09LRL : FullHigh.Rule := .corner [⟨⟨68991757281586176,[5, 6, 1, 7, 8, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3065836756341760,[0, 5, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR09LRL : EfficientHigh.check ruleR09LRL boxR09LRL = true := by decide +kernel

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRL boxR09LRL).symm.trans geometryR09LRL) hit)

def boxR09LRR : Box := [(66026219018932111,75458536021636699),(21222713256085320,28296951008113761),(7074237752028440,14148475504056880),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 1, 11, 7]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (1,1) (.branch (2,3) (.branch (2,0) .done (.branch (1,3) (.branch (2,1) .done .done) .done)) .done) .done))

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 1 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 6 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09RL : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09RLL : Box := [(66026219018932111,75458536021636699),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR09RLL : FullHigh.Rule := .corner [⟨⟨68991757281586176,[5, 6, 1, 7, 8, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3065836756341760,[0, 5, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR09RLL : EfficientHigh.check ruleR09RLL boxR09RLL = true := by decide +kernel

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLL boxR09RLL).symm.trans geometryR09RLL) hit)

def boxR09RLR : Box := [(66026219018932111,75458536021636699),(21222713256085320,28296951008113761),(7074237752028440,14148475504056880),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR09RLR : native3View.lookup (0,12226,3,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,12226,3,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 1 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 6, 1, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR09RR : EfficientHigh.check ruleR09RR boxR09RR = true := by decide +kernel

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RR boxR09RR).symm.trans geometryR09RR) hit)

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 6 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 4 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (0,12226,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR10L : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR10LL : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR10LRL : Box := [(66026219018932111,75458536021636699),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨68991757281586176,[5, 6, 1, 7, 8, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3065836756341760,[0, 5, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(66026219018932111,75458536021636699),(21222713256085320,28296951008113761),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR10LRR : native3View.lookup (0,12226,4,0) = some boxR10LRR := by native_decide

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,12226,4,0),boxR10LRR,exactR10LRR,hit⟩

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 1 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 6 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 4 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (0,12226,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-5439393586742557,0),(-8610882487532389,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR11L : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR11LL : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 6, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR11LRL : Box := [(66026219018932111,75458536021636699),(14148475504056880,21222713256085320),(7074237752028440,14148475504056880),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR11LRL : FullHigh.Rule := .corner [⟨⟨68991757281586176,[5, 6, 1, 7, 8, 0]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩,⟨⟨3065836756341760,[0, 5, 6, 1, 7]⟩,.terminal⟩] .done

theorem geometryR11LRL : EfficientHigh.check ruleR11LRL boxR11LRL = true := by decide +kernel

theorem areaR11LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LRL boxR11LRL).symm.trans geometryR11LRL) hit)

def boxR11LRR : Box := [(66026219018932111,75458536021636699),(21222713256085320,28296951008113761),(7074237752028440,14148475504056880),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR11LRR : native3View.lookup (0,12226,5,0) = some boxR11LRR := by native_decide

theorem areaR11LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,12226,5,0),boxR11LRR,exactR11LRR,hit⟩

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11LR 1 hit with left | right
  · exact areaR11LRL p w left
  · exact areaR11LRR p w right

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 6 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,75458536021636699),(14148475504056880,28296951008113761),(7074237752028440,14148475504056880),(-5439393586742557,0),(-4305441243766195,0),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 6, 1, 11, 3, 4]⟩,(.cut 2 6 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 4 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (0,12226,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def boxR12L : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨12359313505216512,[9, 5, 10, 1, 7, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14575887093839616,[6, 1, 11, 7, 0, 9, 5]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨39139300683109888,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5983092755761920,[0, 9, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def boxR12RL : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def boxR12RLL : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(0,7074237752028440),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨12359313505216512,[9, 5, 10, 1, 7, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14575887093839616,[6, 1, 11, 7, 0, 9, 5]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨39139300683109888,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5983092755761920,[0, 9, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

theorem exactR12RLR : native3View.lookup (0,12338,0,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,12338,0,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 2 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(0,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-4079545190056918,-2719696793371279),(-4305441243766195,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨12359313505216512,[9, 5, 10, 1, 7, 12, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨14575887093839616,[6, 1, 11, 7, 0, 9, 5]⟩,(.cut 0 3 true (.side 1 true) .terminal .terminal)⟩,⟨⟨39139300683109888,[1, 7, 12, 0, 9, 5]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5983092755761920,[0, 9, 2, 1, 7]⟩,.terminal⟩] (.branch (1,0) .done .done)

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 4 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (0,12338,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def boxR13L : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(66026219018932111,75458536021636699),(35371188760142201,38908307636156421),(7074237752028440,14148475504056880),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-2719696793371279,-1359848396685640),(-4305441243766195,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨42905359139013376,[10, 1, 11, 7, 12, 0, 9, 5]⟩,(.cut 3 7 true (.side 12 true) .terminal .terminal)⟩,⟨⟨15837092603009536,[9, 5, 10, 1, 11, 7, 0]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11899968848671744,[1, 11, 7, 0, 9, 5]⟩,(.cut 2 5 true (.side 0 true) .terminal .terminal)⟩,⟨⟨829670340800000,[0, 5, 2, 1, 4]⟩,.terminal⟩,⟨⟨585503106433280,[0, 5, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 6 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (0,12344,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,70742377520284405),(38908307636156421,39792587355159976),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15607224508652455,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR14L : Box := [(66026219018932111,70742377520284405),(38908307636156421,39792587355159976),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15607224508652455,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(66026219018932111,70742377520284405),(38908307636156421,39792587355159976),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-13598483966856393,-12238635570170754),(-15607224508652455,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(66026219018932111,70742377520284405),(38908307636156421,39792587355159976),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-12238635570170754,-10878787173485114),(-15607224508652455,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(66026219018932111,70742377520284405),(38908307636156421,39792587355159976),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-12916323731298583,-10763603109415486),(-12238635570170754,-10878787173485114),(-15607224508652455,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR14LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 2, 6, 1, 11, 7, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR14LRL : EfficientHigh.check ruleR14LRL boxR14LRL = true := by decide +kernel

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRL boxR14LRL).symm.trans geometryR14LRL) hit)

def boxR14LRR : Box := [(66026219018932111,70742377520284405),(38908307636156421,39792587355159976),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-12916323731298583,-10763603109415486),(-12238635570170754,-10878787173485114),(-15607224508652455,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨3971006345036032,[0, 5, 2, 1, 4]⟩,.terminal⟩,⟨⟨4145469795991808,[6, 1, 4, 0, 9, 5]⟩,.terminal⟩,⟨⟨1797778916617472,[6, 1, 11, 4, 0, 9, 5]⟩,.terminal⟩,⟨⟨23936456455288576,[0, 5, 2, 6, 1]⟩,.terminal⟩,⟨⟨38206882524994048,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 3 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(66026219018932111,70742377520284405),(38908307636156421,39792587355159976),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15607224508652455,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨3971006345036032,[0, 5, 2, 1, 4]⟩,.terminal⟩,⟨⟨4145469795991808,[6, 1, 4, 0, 9, 5]⟩,.terminal⟩,⟨⟨1797778916617472,[6, 1, 11, 4, 0, 9, 5]⟩,.terminal⟩,⟨⟨23936456455288576,[0, 5, 2, 6, 1]⟩,.terminal⟩,⟨⟨38206882524994048,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 2 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (0,12353,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(70742377520284405,75458536021636699),(38908307636156421,39792587355159976),(7074237752028440,14148475504056880),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15607224508652455,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(70742377520284405,75458536021636699),(38908307636156421,39792587355159976),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15607224508652455,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(70742377520284405,75458536021636699),(38908307636156421,39792587355159976),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-13598483966856393,-12238635570170754),(-15607224508652455,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 2, 1, 7]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(70742377520284405,75458536021636699),(38908307636156421,39792587355159976),(7074237752028440,10611356628042660),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-12238635570170754,-10878787173485114),(-15607224508652455,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(70742377520284405,75458536021636699),(38908307636156421,39792587355159976),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-12916323731298583,-10763603109415486),(-12238635570170754,-10878787173485114),(-15607224508652455,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR15LRL : native3View.lookup (0,12353,0,0) = some boxR15LRL := by native_decide

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(0,12353,0,0),boxR15LRL,exactR15LRL,hit⟩

def boxR15LRR : Box := [(70742377520284405,75458536021636699),(38908307636156421,39792587355159976),(7074237752028440,10611356628042660),(-9518938776799475,-8159090380113836),(-12916323731298583,-10763603109415486),(-12238635570170754,-10878787173485114),(-15607224508652455,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR15LRR : FullHigh.Rule := .corner [⟨⟨3971006345036032,[0, 5, 2, 1, 4]⟩,.terminal⟩,⟨⟨4145469795991808,[6, 1, 4, 0, 9, 5]⟩,.terminal⟩,⟨⟨1797778916617472,[6, 1, 11, 4, 0, 9, 5]⟩,.terminal⟩,⟨⟨23936456455288576,[0, 5, 2, 6, 1]⟩,.terminal⟩,⟨⟨38206882524994048,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR15LRR : EfficientHigh.check ruleR15LRR boxR15LRR = true := by decide +kernel

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRR boxR15LRR).symm.trans geometryR15LRR) hit)

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LR 3 hit with left | right
  · exact areaR15LRL p w left
  · exact areaR15LRR p w right

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 5 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(70742377520284405,75458536021636699),(38908307636156421,39792587355159976),(10611356628042660,14148475504056880),(-10878787173485114,-8159090380113836),(-12916323731298583,-10763603109415486),(-13598483966856393,-10878787173485114),(-15607224508652455,-15069044353181680),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨3971006345036032,[0, 5, 2, 1, 4]⟩,.terminal⟩,⟨⟨4145469795991808,[6, 1, 4, 0, 9, 5]⟩,.terminal⟩,⟨⟨1797778916617472,[6, 1, 11, 4, 0, 9, 5]⟩,.terminal⟩,⟨⟨23936456455288576,[0, 5, 2, 6, 1]⟩,.terminal⟩,⟨⟨38206882524994048,[0, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 2 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (0,12353,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0000B061
