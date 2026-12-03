import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0272B004
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR00L : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR00RL : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 4]⟩,(.cut 2 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 6 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 8 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (272,364,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,0)]

def boxR01L : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-8610882487532389,-4305441243766195)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 10, 1, 4]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR01RL : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(0,2719696793371278),(-4305441243766195,0)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(56593902016227524,58951981266903670),(155633230544625685,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

def boxR01RRL : Box := [(56593902016227524,58951981266903670),(155633230544625685,162707468296654125),(0,14148475504056880),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR01RRL : native3View.lookup (272,364,5,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(272,364,5,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(56593902016227524,58951981266903670),(162707468296654125,169781706048682566),(0,14148475504056880),(-5439393586742557,0),(-6458161865649292,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,2719696793371278),(-4305441243766195,0)]

theorem exactR01RRR : native3View.lookup (272,364,6,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(272,364,6,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 1 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 8 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (272,364,6,0) = some boxR01 := by native_decide

def boxR02 : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def boxR02L : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-1076360310941549,0)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 4]⟩,.terminal⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 10, 1, 6, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (1,0) .done .done)) .done)

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 6 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (272,408,0,0) = some boxR02 := by native_decide

def boxR03 : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def boxR03L : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-1076360310941549,0)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 6 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (272,408,1,0) = some boxR03 := by native_decide

def boxR04 : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def boxR04L : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 4]⟩,.terminal⟩] (.branch (0,1) (.branch (1,1) .done (.branch (0,3) .done (.branch (2,3) .done (.branch (1,3) (.branch (2,1) .done .done) .done)))) .done)

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 6 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (272,408,2,0) = some boxR04 := by native_decide

def boxR05 : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def boxR05L : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 12, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 1, 11, 6, 12, 4]⟩,(.cut 1 6 true (.side 5 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩] (.branch (1,0) (.branch (0,0) .done (.branch (0,1) .done (.branch (1,1) (.branch (1,3) .done .done) .done))) .done)

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 6 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (272,478,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def boxR06L : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-1076360310941549,0)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 12, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-16318180760227671,-10878787173485114),(-10763603109415486,-8610882487532389),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR06R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 12, 4]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR06R : EfficientHigh.check ruleR06R boxR06R = true := by decide +kernel

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06R boxR06R).symm.trans geometryR06R) hit)

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 6 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (272,478,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def boxR07L : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-1076360310941549,0)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 0 2 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 6 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (272,485,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def boxR08L : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 5, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (272,485,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def boxR09L : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-1076360310941549,0)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 4]⟩,.terminal⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 1, 11, 6, 4]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (272,485,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def boxR10L : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-1076360310941549,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 1, 11, 4]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-5439393586742557,0),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-1076360310941549,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 2 5 true (.side 6 true) .terminal .terminal))⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (272,485,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,0),(0,1359848396685639),(-2152720621883098,0)]

def boxR11L : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-8610882487532389,-4305441243766195),(0,1359848396685639),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 8, 5, 10, 1, 11, 6, 4]⟩,(.cut 0 4 true (.side 2 true) .terminal (.cut 0 3 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(3537118876014220,7074237752028440),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-5439393586742557,0),(-4305441243766195,0),(0,1359848396685639),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (272,486,1,0) = some boxR11 := by native_decide

def boxR12 : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-17221764975064777,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def boxR12L : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-17221764975064777,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def boxR12LL : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-17221764975064777,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-4305441243766195,0)]

def boxR12LLL : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-17221764975064777,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-4305441243766195,0)]

theorem exactR12LLL : native3View.lookup (272,493,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(272,493,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-17221764975064777,-12916323731298583),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-4305441243766195,0)]

def ruleR12LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 10, 11, 6]⟩,.terminal⟩] .done

theorem geometryR12LLR : EfficientHigh.check ruleR12LLR boxR12LLR = true := by decide +kernel

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LLR boxR12LLR).symm.trans geometryR12LLR) hit)

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 1 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-17221764975064777,-12916323731298583),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def ruleR12LR : FullHigh.Rule := .corner [⟨⟨56002392066166784,[2, 10, 1, 11, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11491910108627968,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨2804611725711104,[0, 8, 2, 10, 11]⟩,.terminal⟩,⟨⟨1758680137422080,[0, 2, 10, 1, 6]⟩,.terminal⟩] .done

theorem geometryR12LR : EfficientHigh.check ruleR12LR boxR12LR = true := by decide +kernel

theorem areaR12LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12LR boxR12LR).symm.trans geometryR12LR) hit)

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12L 6 hit with left | right
  · exact areaR12LL p w left
  · exact areaR12LR p w right

def boxR12R : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def boxR12RL : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-4305441243766195,0)]

def boxR12RLL : Box := [(61310060517579817,66026219018932111),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-4305441243766195,0)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨56002392066166784,[2, 10, 1, 11, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11491910108627968,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨2804611725711104,[0, 8, 2, 10, 11]⟩,.terminal⟩,⟨⟨1758680137422080,[0, 2, 10, 1, 6]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(61310060517579817,66026219018932111),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-4305441243766195,0)]

theorem exactR12RLR : native3View.lookup (272,493,1,0) = some boxR12RLR := by native_decide

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(272,493,1,0),boxR12RLR,exactR12RLR,hit⟩

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 1 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨56002392066166784,[2, 10, 1, 11, 4, 0]⟩,(.cut 0 4 true (.side 10 true) .terminal .terminal)⟩,⟨⟨11491910108627968,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨2804611725711104,[0, 8, 2, 10, 11]⟩,.terminal⟩,⟨⟨1758680137422080,[0, 2, 10, 1, 6]⟩,.terminal⟩] .done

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

theorem source_R12 : hybridView.lookup (272,493,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def boxR13L : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def boxR13LL : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def boxR13LLL : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-4305441243766195,0)]

theorem exactR13LLL : native3View.lookup (272,510,0,0) = some boxR13LLL := by native_decide

theorem areaR13LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(272,510,0,0),boxR13LLL,exactR13LLL,hit⟩

def boxR13LLR : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def ruleR13LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR13LLR : EfficientHigh.check ruleR13LLR boxR13LLR = true := by decide +kernel

theorem areaR13LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LLR boxR13LLR).symm.trans geometryR13LLR) hit)

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13LL 6 hit with left | right
  · exact areaR13LLL p w left
  · exact areaR13LLR p w right

def boxR13LR : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨14510366677066240,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨53388924176693248,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4158303184168448,[0, 2, 10, 1, 11]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 4 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def boxR13RL : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 11, 6, 12]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def ruleR13RR : FullHigh.Rule := .corner [⟨⟨14510366677066240,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨53388924176693248,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4158303184168448,[0, 2, 10, 1, 11]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR13RR : EfficientHigh.check ruleR13RR boxR13RR = true := by decide +kernel

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RR boxR13RR).symm.trans geometryR13RR) hit)

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 4 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 5 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (272,510,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-17221764975064777,-8610882487532389),(-10878787173485114,0),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def boxR14L : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-17221764975064777,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def boxR14LL : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def boxR14LLL : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-4305441243766195,0)]

theorem exactR14LLL : native3View.lookup (272,510,1,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(272,510,1,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 6 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-8610882487532389),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨14510366677066240,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨53388924176693248,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4158303184168448,[0, 2, 10, 1, 11]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 4 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-17221764975064777,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def boxR14RL : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 6]⟩,.terminal⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(61310060517579817,66026219018932111),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(-13598483966856393,-12238635570170754),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-4305441243766195,0)]

def ruleR14RR : FullHigh.Rule := .corner [⟨⟨14510366677066240,[0, 2, 10, 1, 4]⟩,.terminal⟩,⟨⟨53388924176693248,[0, 2, 10, 1, 11, 4]⟩,(.cut 1 5 true (.side 10 true) .terminal .terminal)⟩,⟨⟨4158303184168448,[0, 2, 10, 1, 11]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR14RR : EfficientHigh.check ruleR14RR boxR14RR = true := by decide +kernel

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RR boxR14RR).symm.trans geometryR14RR) hit)

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 4 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 5 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (272,510,1,0) = some boxR14 := by native_decide

def boxR15 : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(61310060517579817,66026219018932111),(141484755040568805,148558992792597245),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR15LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 1]⟩,.terminal⟩] .done

theorem geometryR15LL : EfficientHigh.check ruleR15LL boxR15LL = true := by decide +kernel

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LL boxR15LL).symm.trans geometryR15LL) hit)

def boxR15LR : Box := [(61310060517579817,66026219018932111),(148558992792597245,155633230544625685),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-17221764975064777,-12916323731298583),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR15LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 5, 10, 1, 11, 6]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15LR : EfficientHigh.check ruleR15LR boxR15LR = true := by decide +kernel

theorem areaR15LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LR boxR15LR).symm.trans geometryR15LR) hit)

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15L 1 hit with left | right
  · exact areaR15LL p w left
  · exact areaR15LR p w right

def boxR15R : Box := [(61310060517579817,66026219018932111),(141484755040568805,155633230544625685),(7074237752028440,10611356628042660),(-10878787173485114,-9518938776799475),(-17221764975064777,-12916323731298583),(-10878787173485114,-5439393586742557),(-12916323731298583,-8610882487532389),(0,1359848396685639),(-4305441243766195,-2152720621883098)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 10, 1, 11, 6]⟩,(.cut 1 4 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 6 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (272,642,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0272B004
