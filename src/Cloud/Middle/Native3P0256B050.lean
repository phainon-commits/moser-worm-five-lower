import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0256B050
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR00L : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 2, 10, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (2,3) .done (.branch (0,0) .done .done)))

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR00RL : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR00RLL : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

theorem exactR00RLL : native3View.lookup (256,12762,0,0) = some boxR00RLL := by native_decide

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,12762,0,0),boxR00RLL,exactR00RLL,hit⟩

def boxR00RLR : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨23209974384898816,[5, 1, 6, 4, 0, 8]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨15606526451680000,[0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨15729782517703936,[4, 8, 2, 1, 6]⟩,.terminal⟩,⟨⟨17511310683645184,[6, 4, 8, 2, 5, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 3 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR00RRL : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

theorem exactR00RRL : native3View.lookup (256,12762,1,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,12762,1,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨23209974384898816,[5, 1, 6, 4, 0, 8]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨15606526451680000,[0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨15729782517703936,[4, 8, 2, 1, 6]⟩,.terminal⟩,⟨⟨17511310683645184,[6, 4, 8, 2, 5, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 3 hit with left | right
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

theorem source_R00 : hybridView.lookup (256,12762,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(0,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01L : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01LL : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR01LLL : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

theorem exactR01LLL : native3View.lookup (256,12762,2,0) = some boxR01LLL := by native_decide

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,12762,2,0),boxR01LLL,exactR01LLL,hit⟩

def boxR01LLR : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR01LLR : FullHigh.Rule := .corner [⟨⟨23209974384898816,[5, 1, 6, 4, 0, 8]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨15606526451680000,[0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨15729782517703936,[4, 8, 2, 1, 6]⟩,.terminal⟩,⟨⟨17511310683645184,[6, 4, 8, 2, 5, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01LLR : EfficientHigh.check ruleR01LLR boxR01LLR = true := by decide +kernel

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLR boxR01LLR).symm.trans geometryR01LLR) hit)

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 3 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01LRL : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR01LRL : native3View.lookup (256,12762,3,0) = some boxR01LRL := by native_decide

theorem areaR01LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,12762,3,0),boxR01LRL,exactR01LRL,hit⟩

def boxR01LRR : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR01LRR : FullHigh.Rule := .corner [⟨⟨23209974384898816,[5, 1, 6, 4, 0, 8]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨15606526451680000,[0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨15729782517703936,[4, 8, 2, 1, 6]⟩,.terminal⟩,⟨⟨17511310683645184,[6, 4, 8, 2, 5, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01LRR : EfficientHigh.check ruleR01LRR boxR01LRR = true := by decide +kernel

theorem areaR01LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LRR boxR01LRR).symm.trans geometryR01LRR) hit)

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LR 3 hit with left | right
  · exact areaR01LRL p w left
  · exact areaR01LRR p w right

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 7 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-4305441243766195,0)]

def boxR01RL : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR01RLL : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

theorem exactR01RLL : native3View.lookup (256,12762,4,0) = some boxR01RLL := by native_decide

theorem areaR01RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,12762,4,0),boxR01RLL,exactR01RLL,hit⟩

def boxR01RLR : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR01RLR : FullHigh.Rule := .corner [⟨⟨23209974384898816,[5, 1, 6, 4, 0, 8]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨15606526451680000,[0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨15729782517703936,[4, 8, 2, 1, 6]⟩,.terminal⟩,⟨⟨17511310683645184,[6, 4, 8, 2, 5, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01RLR : EfficientHigh.check ruleR01RLR boxR01RLR = true := by decide +kernel

theorem areaR01RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RLR boxR01RLR).symm.trans geometryR01RLR) hit)

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RL 3 hit with left | right
  · exact areaR01RLL p w left
  · exact areaR01RLR p w right

def boxR01RR : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR01RRL : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

theorem exactR01RRL : native3View.lookup (256,12762,5,0) = some boxR01RRL := by native_decide

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,12762,5,0),boxR01RRL,exactR01RRL,hit⟩

def boxR01RRR : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR01RRR : FullHigh.Rule := .corner [⟨⟨23209974384898816,[5, 1, 6, 4, 0, 8]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨15606526451680000,[0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨15729782517703936,[4, 8, 2, 1, 6]⟩,.terminal⟩,⟨⟨17511310683645184,[6, 4, 8, 2, 5, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01RRR : EfficientHigh.check ruleR01RRR boxR01RRR = true := by decide +kernel

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRR boxR01RRR).symm.trans geometryR01RRR) hit)

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 3 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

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

theorem source_R01 : hybridView.lookup (256,12762,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(14148475504056880,28296951008113761),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 2, 10, 1, 11]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (0,0) .done .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR02RL : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 2, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR02RRL : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

theorem exactR02RRL : native3View.lookup (256,12762,6,0) = some boxR02RRL := by native_decide

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,12762,6,0),boxR02RRL,exactR02RRL,hit⟩

def boxR02RRR : Box := [(70742377520284405,75458536021636699),(152096111668611465,155633230544625685),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-17678029156913310,-16318180760227671),(-17221764975064777,-12916323731298583),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR02RRR : FullHigh.Rule := .corner [⟨⟨23209974384898816,[5, 1, 6, 4, 0, 8]⟩,(.cut 2 5 true (.side 4 true) .terminal .terminal)⟩,⟨⟨15606526451680000,[0, 8, 2, 1, 4]⟩,.terminal⟩,⟨⟨15729782517703936,[4, 8, 2, 1, 6]⟩,.terminal⟩,⟨⟨17511310683645184,[6, 4, 8, 2, 5, 1]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR02RRR : EfficientHigh.check ruleR02RRR boxR02RRR = true := by decide +kernel

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRR boxR02RRR).symm.trans geometryR02RRR) hit)

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 3 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 7 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (256,12762,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR03L : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR03LL : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292)]

def ruleR03LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 2, 10, 1, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LL : EfficientHigh.check ruleR03LL boxR03LL = true := by decide +kernel

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LL boxR03LL).symm.trans geometryR03LL) hit)

def boxR03LR : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR03LRL : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR03LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 2, 10, 1, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LRL : EfficientHigh.check ruleR03LRL boxR03LRL = true := by decide +kernel

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRL boxR03LRL).symm.trans geometryR03LRL) hit)

def boxR03LRR : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 2, 10, 1, 11, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 2 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR03R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1]⟩,.terminal⟩] .done

theorem geometryR03R : EfficientHigh.check ruleR03R boxR03R = true := by decide +kernel

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03R boxR03R).symm.trans geometryR03R) hit)

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (256,12767,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR04L : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR04LL : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 10, 1, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR04LRL : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 10, 1, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 10, 1, 11, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 2 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 1]⟩,.terminal⟩] (.branch (0,0) .done .done)

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (256,12767,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR05L : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR05LL : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR05LLL : native3View.lookup (256,12767,0,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,12767,0,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR05LLR : native3View.lookup (256,12767,1,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,12767,1,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 2 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 2, 5, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 8 true) .terminal (.cut 1 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR05RL : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR05RLL : native3View.lookup (256,12767,2,0) = some boxR05RLL := by native_decide

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,12767,2,0),boxR05RLL,exactR05RLL,hit⟩

def boxR05RLR : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 2 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05RR : EfficientHigh.check ruleR05RR boxR05RR = true := by decide +kernel

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RR boxR05RR).symm.trans geometryR05RR) hit)

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 8 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 3 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (256,12767,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06L : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06LL : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 10, 1, 11, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06RL : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(66026219018932111,68384298269608258),(155633230544625685,157401789982632795),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 1, 11, 12]⟩,(.rotate 3 .terminal)⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR06 3 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (256,12767,3,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR07L : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR07LL : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292)]

def ruleR07LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 2, 10, 1, 6, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LL : EfficientHigh.check ruleR07LL boxR07LL = true := by decide +kernel

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LL boxR07LL).symm.trans geometryR07LL) hit)

def boxR07LR : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR07LRL : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 2, 10, 1, 6, 0]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR07LRR : native3View.lookup (256,12769,0,0) = some boxR07LRR := by native_decide

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,12769,0,0),boxR07LRR,exactR07LRR,hit⟩

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 2 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 8 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 6]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 3 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (256,12769,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR08L : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR08LL : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 10, 1, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR08LRL : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR08LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 10, 1, 6, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08LRL : EfficientHigh.check ruleR08LRL boxR08LRL = true := by decide +kernel

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LRL boxR08LRL).symm.trans geometryR08LRL) hit)

def boxR08LRR : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

theorem exactR08LRR : native3View.lookup (256,12769,1,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,12769,1,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 2 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 8 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 1]⟩,.terminal⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 3 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (256,12769,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR09L : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR09LL : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 2, 10, 1, 12, 0]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 1, 12]⟩,.terminal⟩] .done

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 8 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR09R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 1]⟩,.terminal⟩] .done

theorem geometryR09R : EfficientHigh.check ruleR09R boxR09R = true := by decide +kernel

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09R boxR09R).symm.trans geometryR09R) hit)

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 3 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (256,12769,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR10L : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR10LL : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR10LLL : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR10LLL : native3View.lookup (256,12769,2,0) = some boxR10LLL := by native_decide

theorem areaR10LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,12769,2,0),boxR10LLL,exactR10LLL,hit⟩

def boxR10LLR : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR10LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 1, 11, 0]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR10LLR : EfficientHigh.check ruleR10LLR boxR10LLR = true := by decide +kernel

theorem areaR10LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LLR boxR10LLR).symm.trans geometryR10LLR) hit)

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LL 2 hit with left | right
  · exact areaR10LLL p w left
  · exact areaR10LLR p w right

def boxR10LR : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR10LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 2, 1, 11, 12, 0]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10LR : EfficientHigh.check ruleR10LR boxR10LR = true := by decide +kernel

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LR boxR10LR).symm.trans geometryR10LR) hit)

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 8 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR10RL : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 8, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR10RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 12]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10RR : EfficientHigh.check ruleR10RR boxR10RR = true := by decide +kernel

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RR boxR10RR).symm.trans geometryR10RR) hit)

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 8 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 3 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (256,12769,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-4305441243766195,0)]

def boxR11L : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-4305441243766195,0)]

def boxR11LL : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 10, 1, 11, 6, 0]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 8 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(66026219018932111,68384298269608258),(157401789982632795,159170349420639905),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-16145404664123229,-15069044353181680),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 1]⟩,.terminal⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 3 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (256,12769,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,68384298269608258),(155633230544625685,159170349420639905),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR12L : Box := [(66026219018932111,68384298269608258),(155633230544625685,159170349420639905),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 10, 1, 12, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(66026219018932111,68384298269608258),(155633230544625685,159170349420639905),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 8, 2, 10, 1, 12]⟩,(.cut 0 4 true (.side 7 true) .terminal .terminal)⟩] .done

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (256,12770,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,68384298269608258),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR13L : Box := [(66026219018932111,68384298269608258),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(66026219018932111,68384298269608258),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 1, 11, 6]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (256,12770,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(66026219018932111,68384298269608258),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def boxR14L : Box := [(66026219018932111,68384298269608258),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 8, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(66026219018932111,68384298269608258),(155633230544625685,159170349420639905),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-15069044353181680,-12916323731298583),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 7, 2, 1, 6]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (256,12770,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,68384298269608258),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR15L : Box := [(66026219018932111,68384298269608258),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨19392675677498624,[4, 8, 1, 6, 0]⟩,.terminal⟩,⟨⟨36501664060681984,[6, 0, 4, 7, 8, 2, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16163254299747328,[0, 4, 7, 8, 5, 1]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] (.branch (0,3) (.branch (1,0) .done (.branch (0,1) .done (.branch (1,3) (.branch (1,1) .done .done) .done))) .done)

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(66026219018932111,68384298269608258),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR15RL : Box := [(66026219018932111,68384298269608258),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR15RLL : Box := [(66026219018932111,68384298269608258),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 8, 2, 10, 1, 6]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(66026219018932111,68384298269608258),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-17221764975064777,-15069044353181680),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR15RLR : native3View.lookup (256,12771,0,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,12771,0,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 8 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(66026219018932111,68384298269608258),(159170349420639905,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-13454503886769358,-12916323731298583),(-16998104958570491,-16318180760227671),(-15069044353181680,-12916323731298583),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨19392675677498624,[4, 8, 1, 6, 0]⟩,.terminal⟩,⟨⟨36501664060681984,[6, 0, 4, 7, 8, 2, 1]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨16163254299747328,[0, 4, 7, 8, 5, 1]⟩,(.cut 2 5 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 6 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (256,12771,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0256B050
