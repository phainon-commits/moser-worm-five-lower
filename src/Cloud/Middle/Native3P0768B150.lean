import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B150
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,0)]

def boxR00L : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,0)]

def boxR00LL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00LLL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR00LLL : native3View.lookup (768,26280,15,0) = some boxR00LLL := by native_decide

theorem areaR00LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26280,15,0),boxR00LLL,exactR00LLL,hit⟩

def boxR00LLR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 11]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR00LLR : EfficientHigh.check ruleR00LLR boxR00LLR = true := by decide +kernel

theorem areaR00LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LLR boxR00LLR).symm.trans geometryR00LLR) hit)

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LL 2 hit with left | right
  · exact areaR00LLL p w left
  · exact areaR00LLR p w right

def boxR00LR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 1, 11]⟩,.terminal⟩] .done

theorem geometryR00LR : EfficientHigh.check ruleR00LR boxR00LR = true := by decide +kernel

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LR boxR00LR).symm.trans geometryR00LR) hit)

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 8 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,0)]

def boxR00RL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR00RLL : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00RLL : EfficientHigh.check ruleR00RLL boxR00RLL = true := by decide +kernel

theorem areaR00RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLL boxR00RLL).symm.trans geometryR00RLL) hit)

def boxR00RLR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR00RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR00RLR : EfficientHigh.check ruleR00RLR boxR00RLR = true := by decide +kernel

theorem areaR00RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RLR boxR00RLR).symm.trans geometryR00RLR) hit)

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RL 2 hit with left | right
  · exact areaR00RLL p w left
  · exact areaR00RLR p w right

def boxR00RR : Box := [(70742377520284405,73100456770960552),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-9687242798473938),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 1, 11, 4]⟩,(.rotate 2 .terminal)⟩] .done

theorem geometryR00RR : EfficientHigh.check ruleR00RR boxR00RR = true := by decide +kernel

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RR boxR00RR).symm.trans geometryR00RR) hit)

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00R 8 hit with left | right
  · exact areaR00RL p w left
  · exact areaR00RR p w right

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 3 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,26280,5,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR01L : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR01LL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR01LLL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292)]

def ruleR01LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 10, 1]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01LLL : EfficientHigh.check ruleR01LLL boxR01LLL = true := by decide +kernel

theorem areaR01LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LLL boxR01LLL).symm.trans geometryR01LLL) hit)

def boxR01LLR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR01LLR : native3View.lookup (768,26282,0,0) = some boxR01LLR := by native_decide

theorem areaR01LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26282,0,0),boxR01LLR,exactR01LLR,hit⟩

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01LL 8 hit with left | right
  · exact areaR01LLL p w left
  · exact areaR01LLR p w right

def boxR01LR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨30032448002533120,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9314146817459456,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨32710999217935360,[4, 0, 6, 2, 1]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR01RL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨30032448002533120,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9314146817459456,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨32710999217935360,[4, 0, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR01RRL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292)]

def ruleR01RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01RRL : EfficientHigh.check ruleR01RRL boxR01RRL = true := by decide +kernel

theorem areaR01RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RRL boxR01RRL).symm.trans geometryR01RRL) hit)

def boxR01RRR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR01RRR : native3View.lookup (768,26282,1,0) = some boxR01RRR := by native_decide

theorem areaR01RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26282,1,0),boxR01RRR,exactR01RRR,hit⟩

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01RR 8 hit with left | right
  · exact areaR01RRL p w left
  · exact areaR01RRR p w right

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 3 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,26282,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR02L : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR02LL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR02LLL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR02LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1]⟩,.terminal⟩] .done

theorem geometryR02LLL : EfficientHigh.check ruleR02LLL boxR02LLL = true := by decide +kernel

theorem areaR02LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LLL boxR02LLL).symm.trans geometryR02LLL) hit)

def boxR02LLR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

theorem exactR02LLR : native3View.lookup (768,26282,2,0) = some boxR02LLR := by native_decide

theorem areaR02LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26282,2,0),boxR02LLR,exactR02LLR,hit⟩

theorem areaR02LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02LL 8 hit with left | right
  · exact areaR02LLL p w left
  · exact areaR02LLR p w right

def boxR02LR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR02LR : FullHigh.Rule := .corner [⟨⟨30032448002533120,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9314146817459456,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨32710999217935360,[4, 0, 6, 2, 1]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR02LR : EfficientHigh.check ruleR02LR boxR02LR = true := by decide +kernel

theorem areaR02LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02LR boxR02LR).symm.trans geometryR02LR) hit)

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02L 6 hit with left | right
  · exact areaR02LL p w left
  · exact areaR02LR p w right

def boxR02R : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR02RL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR02RL : FullHigh.Rule := .corner [⟨⟨30032448002533120,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9314146817459456,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨32710999217935360,[4, 0, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR02RL : EfficientHigh.check ruleR02RL boxR02RL = true := by decide +kernel

theorem areaR02RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RL boxR02RL).symm.trans geometryR02RL) hit)

def boxR02RR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR02RRL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR02RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR02RRL : EfficientHigh.check ruleR02RRL boxR02RRL = true := by decide +kernel

theorem areaR02RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02RRL boxR02RRL).symm.trans geometryR02RRL) hit)

def boxR02RRR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

theorem exactR02RRR : native3View.lookup (768,26282,3,0) = some boxR02RRR := by native_decide

theorem areaR02RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26282,3,0),boxR02RRR,exactR02RRR,hit⟩

theorem areaR02RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02RR 8 hit with left | right
  · exact areaR02RRL p w left
  · exact areaR02RRR p w right

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02R 6 hit with left | right
  · exact areaR02RL p w left
  · exact areaR02RR p w right

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 3 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,26282,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR03L : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR03LL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03LLL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR03LLL : native3View.lookup (768,26282,4,0) = some boxR03LLL := by native_decide

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26282,4,0),boxR03LLL,exactR03LLL,hit⟩

def boxR03LLR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03LLR : FullHigh.Rule := .corner [⟨⟨30032448002533120,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9314146817459456,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨32710999217935360,[4, 0, 6, 2, 1]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR03LLR : EfficientHigh.check ruleR03LLR boxR03LLR = true := by decide +kernel

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLR boxR03LLR).symm.trans geometryR03LLR) hit)

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 6 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03LRL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR03LRL : native3View.lookup (768,26282,5,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26282,5,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03LRR : FullHigh.Rule := .corner [⟨⟨30032448002533120,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9314146817459456,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨32710999217935360,[4, 0, 6, 2, 1]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR03LRR : EfficientHigh.check ruleR03LRR boxR03LRR = true := by decide +kernel

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LRR boxR03LRR).symm.trans geometryR03LRR) hit)

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 6 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 8 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR03RL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RLL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03RLL : FullHigh.Rule := .corner [⟨⟨30032448002533120,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9314146817459456,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨32710999217935360,[4, 0, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR03RLL : EfficientHigh.check ruleR03RLL boxR03RLL = true := by decide +kernel

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RLL boxR03RLL).symm.trans geometryR03RLL) hit)

def boxR03RLR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR03RLR : native3View.lookup (768,26282,6,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26282,6,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 6 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR03RRL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR03RRL : FullHigh.Rule := .corner [⟨⟨30032448002533120,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9314146817459456,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨32710999217935360,[4, 0, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR03RRL : EfficientHigh.check ruleR03RRL boxR03RRL = true := by decide +kernel

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRL boxR03RRL).symm.trans geometryR03RRL) hit)

def boxR03RRR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR03RRR : native3View.lookup (768,26282,7,0) = some boxR03RRR := by native_decide

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26282,7,0),boxR03RRR,exactR03RRR,hit⟩

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 6 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 8 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 3 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,26282,2,0) = some boxR03 := by native_decide

def boxR04 : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04L : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04LL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04LLL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR04LLL : native3View.lookup (768,26282,8,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26282,8,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨30032448002533120,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9314146817459456,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨32710999217935360,[4, 0, 6, 2, 1]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 6 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04LRL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 11, 12]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (1,1) .done (.branch (2,3) .done .done)) .done)

theorem geometryR04LRL : EfficientHigh.check ruleR04LRL boxR04LRL = true := by decide +kernel

theorem areaR04LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRL boxR04LRL).symm.trans geometryR04LRL) hit)

def boxR04LRR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04LRR : FullHigh.Rule := .corner [⟨⟨30032448002533120,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9314146817459456,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨32710999217935360,[4, 0, 6, 2, 1]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR04LRR : EfficientHigh.check ruleR04LRR boxR04LRR = true := by decide +kernel

theorem areaR04LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LRR boxR04LRR).symm.trans geometryR04LRR) hit)

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LR 6 hit with left | right
  · exact areaR04LRL p w left
  · exact areaR04LRR p w right

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 8 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR04RL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04RLL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04RLL : FullHigh.Rule := .corner [⟨⟨30032448002533120,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9314146817459456,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨32710999217935360,[4, 0, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR04RLL : EfficientHigh.check ruleR04RLL boxR04RLL = true := by decide +kernel

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLL boxR04RLL).symm.trans geometryR04RLL) hit)

def boxR04RLR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 6 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR04RRL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RRL : FullHigh.Rule := .corner [⟨⟨30032448002533120,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9314146817459456,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨32710999217935360,[4, 0, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR04RRL : EfficientHigh.check ruleR04RRL boxR04RRL = true := by decide +kernel

theorem areaR04RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRL boxR04RRL).symm.trans geometryR04RRL) hit)

def boxR04RRR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR04RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 12, 4]⟩,(.cut 1 6 true (.side 2 true) (.cut 1 4 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR04RRR : EfficientHigh.check ruleR04RRR boxR04RRR = true := by decide +kernel

theorem areaR04RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RRR boxR04RRR).symm.trans geometryR04RRR) hit)

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RR 6 hit with left | right
  · exact areaR04RRL p w left
  · exact areaR04RRR p w right

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 8 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 3 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,26282,3,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR05L : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR05LL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05LLL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR05LLL : native3View.lookup (768,26282,9,0) = some boxR05LLL := by native_decide

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26282,9,0),boxR05LLL,exactR05LLL,hit⟩

def boxR05LLR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05LLR : FullHigh.Rule := .corner [⟨⟨30032448002533120,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9314146817459456,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨32710999217935360,[4, 0, 6, 2, 1]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR05LLR : EfficientHigh.check ruleR05LLR boxR05LLR = true := by decide +kernel

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLR boxR05LLR).symm.trans geometryR05LLR) hit)

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 6 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05LRL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 1, 11]⟩,.terminal⟩] .done

theorem geometryR05LRL : EfficientHigh.check ruleR05LRL boxR05LRL = true := by decide +kernel

theorem areaR05LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRL boxR05LRL).symm.trans geometryR05LRL) hit)

def boxR05LRR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05LRR : FullHigh.Rule := .corner [⟨⟨30032448002533120,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9314146817459456,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨32710999217935360,[4, 0, 6, 2, 1]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR05LRR : EfficientHigh.check ruleR05LRR boxR05LRR = true := by decide +kernel

theorem areaR05LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LRR boxR05LRR).symm.trans geometryR05LRR) hit)

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LR 6 hit with left | right
  · exact areaR05LRL p w left
  · exact areaR05LRR p w right

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 8 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR05RL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05RLL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨30032448002533120,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9314146817459456,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨32710999217935360,[4, 0, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR05RLR : native3View.lookup (768,26282,10,0) = some boxR05RLR := by native_decide

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26282,10,0),boxR05RLR,exactR05RLR,hit⟩

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 6 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR05RRL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨30032448002533120,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9314146817459456,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨32710999217935360,[4, 0, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR05RRR : native3View.lookup (768,26282,11,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26282,11,0),boxR05RRR,exactR05RRR,hit⟩

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 6 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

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

theorem source_R05 : hybridView.lookup (768,26282,4,0) = some boxR05 := by native_decide

def boxR06 : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06L : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06LL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR06LLL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 10, 1, 11]⟩,(.cut 0 3 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR06LLR : FullHigh.Rule := .corner [⟨⟨30032448002533120,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9314146817459456,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨32710999217935360,[4, 0, 6, 2, 1]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR06LLR : EfficientHigh.check ruleR06LLR boxR06LLR = true := by decide +kernel

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLR boxR06LLR).symm.trans geometryR06LLR) hit)

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 6 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06LRL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 1, 11]⟩,.terminal⟩] .done

theorem geometryR06LRL : EfficientHigh.check ruleR06LRL boxR06LRL = true := by decide +kernel

theorem areaR06LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRL boxR06LRL).symm.trans geometryR06LRL) hit)

def boxR06LRR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06LRR : FullHigh.Rule := .corner [⟨⟨30032448002533120,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9314146817459456,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨32710999217935360,[4, 0, 6, 2, 1]⟩,.terminal⟩] (.branch (0,3) .done .done)

theorem geometryR06LRR : EfficientHigh.check ruleR06LRR boxR06LRR = true := by decide +kernel

theorem areaR06LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LRR boxR06LRR).symm.trans geometryR06LRR) hit)

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LR 6 hit with left | right
  · exact areaR06LRL p w left
  · exact areaR06LRR p w right

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 8 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR06RL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR06RLL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR06RLL : FullHigh.Rule := .corner [⟨⟨30032448002533120,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9314146817459456,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨32710999217935360,[4, 0, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR06RLL : EfficientHigh.check ruleR06RLL boxR06RLL = true := by decide +kernel

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLL boxR06RLL).symm.trans geometryR06RLL) hit)

def boxR06RLR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 8, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 6 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def boxR06RRL : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR06RRL : FullHigh.Rule := .corner [⟨⟨30032448002533120,[6, 2, 7, 1, 8, 4]⟩,.terminal⟩,⟨⟨9314146817459456,[4, 6, 2, 1, 8]⟩,.terminal⟩,⟨⟨32710999217935360,[4, 0, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR06RRL : EfficientHigh.check ruleR06RRL boxR06RRL = true := by decide +kernel

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRL boxR06RRL).symm.trans geometryR06RRL) hit)

def boxR06RRR : Box := [(70742377520284405,73100456770960552),(350174768725407793,353711887601422013),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9149062643003164,-8610882487532389),(-18357953355256130,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR06RRR : native3View.lookup (768,26282,12,0) = some boxR06RRR := by native_decide

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26282,12,0),boxR06RRR,exactR06RRR,hit⟩

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 6 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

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

theorem source_R06 : hybridView.lookup (768,26282,5,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR07L : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR07LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR07LLL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR07LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 10, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) .done .done)

theorem geometryR07LLL : EfficientHigh.check ruleR07LLL boxR07LLL = true := by decide +kernel

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLL boxR07LLL).symm.trans geometryR07LLL) hit)

def boxR07LLR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨35007627617112320,[6, 2, 1, 3, 5, 4]⟩,.terminal⟩,⟨⟨37049966420815616,[4, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 6 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR07LRL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

theorem exactR07LRL : native3View.lookup (768,26284,0,0) = some boxR07LRL := by native_decide

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26284,0,0),boxR07LRL,exactR07LRL,hit⟩

def boxR07LRR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨35007627617112320,[6, 2, 1, 3, 5, 4]⟩,.terminal⟩,⟨⟨37049966420815616,[4, 6, 2, 1]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR07L 3 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR07RL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR07RLL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR07RLR : FullHigh.Rule := .corner [⟨⟨35007627617112320,[6, 2, 1, 3, 5, 4]⟩,.terminal⟩,⟨⟨37049966420815616,[4, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR07RLR : EfficientHigh.check ruleR07RLR boxR07RLR = true := by decide +kernel

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLR boxR07RLR).symm.trans geometryR07RLR) hit)

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 6 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR07RRL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

theorem exactR07RRL : native3View.lookup (768,26284,1,0) = some boxR07RRL := by native_decide

theorem areaR07RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26284,1,0),boxR07RRL,exactR07RRL,hit⟩

def boxR07RRR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR07RRR : FullHigh.Rule := .corner [⟨⟨35007627617112320,[6, 2, 1, 3, 5, 4]⟩,.terminal⟩,⟨⟨37049966420815616,[4, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR07RRR : EfficientHigh.check ruleR07RRR boxR07RRR = true := by decide +kernel

theorem areaR07RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RRR boxR07RRR).symm.trans geometryR07RRR) hit)

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RR 6 hit with left | right
  · exact areaR07RRL p w left
  · exact areaR07RRR p w right

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07R 3 hit with left | right
  · exact areaR07RL p w left
  · exact areaR07RR p w right

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 7 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,26284,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def boxR08L : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR08LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR08LLL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR08LLL : native3View.lookup (768,26284,2,0) = some boxR08LLL := by native_decide

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26284,2,0),boxR08LLL,exactR08LLL,hit⟩

def boxR08LLR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR08LLR : native3View.lookup (768,26284,3,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26284,3,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 8 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR08LRL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR08LRL : native3View.lookup (768,26284,4,0) = some boxR08LRL := by native_decide

theorem areaR08LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26284,4,0),boxR08LRL,exactR08LRL,hit⟩

def boxR08LRR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR08LRR : native3View.lookup (768,26284,5,0) = some boxR08LRR := by native_decide

theorem areaR08LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26284,5,0),boxR08LRR,exactR08LRR,hit⟩

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LR 8 hit with left | right
  · exact areaR08LRL p w left
  · exact areaR08LRR p w right

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08RL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08RLL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR08RLL : native3View.lookup (768,26284,6,0) = some boxR08RLL := by native_decide

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26284,6,0),boxR08RLL,exactR08RLL,hit⟩

def boxR08RLR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR08RLR : native3View.lookup (768,26284,7,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26284,7,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 8 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR08RRL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR08RRL : native3View.lookup (768,26284,8,0) = some boxR08RRL := by native_decide

theorem areaR08RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26284,8,0),boxR08RRL,exactR08RRL,hit⟩

def boxR08RRR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR08RRR : native3View.lookup (768,26284,9,0) = some boxR08RRR := by native_decide

theorem areaR08RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26284,9,0),boxR08RRR,exactR08RRR,hit⟩

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RR 8 hit with left | right
  · exact areaR08RRL p w left
  · exact areaR08RRR p w right

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 7 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,26284,2,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-4305441243766195,0)]

def boxR09L : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR09LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR09LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 1, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09LL : EfficientHigh.check ruleR09LL boxR09LL = true := by decide +kernel

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LL boxR09LL).symm.trans geometryR09LL) hit)

def boxR09LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR09LRL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR09LRL : native3View.lookup (768,26284,10,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26284,10,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR09LRR : native3View.lookup (768,26284,11,0) = some boxR09LRR := by native_decide

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26284,11,0),boxR09LRR,exactR09LRR,hit⟩

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 8 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09RL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 1, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR09RRL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR09RRL : native3View.lookup (768,26284,12,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26284,12,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

theorem exactR09RRR : native3View.lookup (768,26284,13,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26284,13,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 8 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 7 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,26284,3,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR10L : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR10LL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR10LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 7, 1, 5]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR10LL : EfficientHigh.check ruleR10LL boxR10LL = true := by decide +kernel

theorem areaR10LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LL boxR10LL).symm.trans geometryR10LL) hit)

def boxR10LR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR10LRL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR10LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 5, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR10LRL : EfficientHigh.check ruleR10LRL boxR10LRL = true := by decide +kernel

theorem areaR10LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRL boxR10LRL).symm.trans geometryR10LRL) hit)

def boxR10LRR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR10LRR : FullHigh.Rule := .corner [⟨⟨35007627617112320,[6, 2, 1, 3, 5, 4]⟩,.terminal⟩,⟨⟨37049966420815616,[4, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR10LRR : EfficientHigh.check ruleR10LRR boxR10LRR = true := by decide +kernel

theorem areaR10LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10LRR boxR10LRR).symm.trans geometryR10LRR) hit)

theorem areaR10LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10LR 6 hit with left | right
  · exact areaR10LRL p w left
  · exact areaR10LRR p w right

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10L 3 hit with left | right
  · exact areaR10LL p w left
  · exact areaR10LR p w right

def boxR10R : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR10RL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR10RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 10, 1, 11, 5]⟩,(.cut 3 7 true (.side 10 true) .terminal .terminal)⟩] .done

theorem geometryR10RL : EfficientHigh.check ruleR10RL boxR10RL = true := by decide +kernel

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RL boxR10RL).symm.trans geometryR10RL) hit)

def boxR10RR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR10RRL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 5, 4]⟩,(.cut 1 7 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(14148475504056880,21222713256085320),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨35007627617112320,[6, 2, 1, 3, 5, 4]⟩,.terminal⟩,⟨⟨37049966420815616,[4, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 6 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 7 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (768,26284,4,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,0),(-8610882487532389,-4305441243766195)]

def boxR11L : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 6, 2, 1, 11]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) (.branch (1,1) .done (.branch (2,0) .done (.branch (1,0) .done (.branch (0,3) .done (.branch (0,1) .done (.branch (0,0) .done .done)))))) .done) .done)

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(21222713256085320,28296951008113761),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR11RL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(21222713256085320,28296951008113761),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR11RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 6, 2, 7, 1, 11, 5]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR11RL : EfficientHigh.check ruleR11RL boxR11RL = true := by decide +kernel

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RL boxR11RL).symm.trans geometryR11RL) hit)

def boxR11RR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR11RRL : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR11RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 5, 4]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RRL : EfficientHigh.check ruleR11RRL boxR11RRL = true := by decide +kernel

theorem areaR11RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRL boxR11RRL).symm.trans geometryR11RRL) hit)

def boxR11RRR : Box := [(73100456770960552,75458536021636699),(339563412097365133,343100530973379353),(21222713256085320,28296951008113761),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-17678029156913310),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR11RRR : FullHigh.Rule := .corner [⟨⟨35007627617112320,[6, 2, 1, 3, 5, 4]⟩,.terminal⟩,⟨⟨37049966420815616,[4, 6, 2, 1]⟩,.terminal⟩] .done

theorem geometryR11RRR : EfficientHigh.check ruleR11RRR boxR11RRR = true := by decide +kernel

theorem areaR11RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RRR boxR11RRR).symm.trans geometryR11RRR) hit)

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RR 6 hit with left | right
  · exact areaR11RRL p w left
  · exact areaR11RRR p w right

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 7 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,26284,5,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR12L : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨48239454182327040,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨6521798551163392,[4, 6, 2, 1, 3]⟩,.terminal⟩,⟨⟨17296341304437504,[4, 6, 2, 1, 5]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR12RL : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨48239454182327040,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨6521798551163392,[4, 6, 2, 1, 3]⟩,.terminal⟩,⟨⟨17296341304437504,[4, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR12RRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292)]

def ruleR12RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 5, 4]⟩,(.cut 1 5 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR12RRL : EfficientHigh.check ruleR12RRL boxR12RRL = true := by decide +kernel

theorem areaR12RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RRL boxR12RRL).symm.trans geometryR12RRL) hit)

def boxR12RRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR12RRR : native3View.lookup (768,26285,0,0) = some boxR12RRR := by native_decide

theorem areaR12RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26285,0,0),boxR12RRR,exactR12RRR,hit⟩

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RR 8 hit with left | right
  · exact areaR12RRL p w left
  · exact areaR12RRR p w right

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 6 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 3 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,26285,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR13L : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨48239454182327040,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨6521798551163392,[4, 6, 2, 1, 3]⟩,.terminal⟩,⟨⟨17296341304437504,[4, 6, 2, 1, 5]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR13RL : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def ruleR13RL : FullHigh.Rule := .corner [⟨⟨48239454182327040,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨6521798551163392,[4, 6, 2, 1, 3]⟩,.terminal⟩,⟨⟨17296341304437504,[4, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR13RL : EfficientHigh.check ruleR13RL boxR13RL = true := by decide +kernel

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RL boxR13RL).symm.trans geometryR13RL) hit)

def boxR13RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR13RRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 5, 4]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

theorem exactR13RRR : native3View.lookup (768,26285,1,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26285,1,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 8 hit with left | right
  · exact areaR13RRL p w left
  · exact areaR13RRR p w right

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13R 6 hit with left | right
  · exact areaR13RL p w left
  · exact areaR13RR p w right

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 3 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (768,26285,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR14L : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨48239454182327040,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨6521798551163392,[4, 6, 2, 1, 3]⟩,.terminal⟩,⟨⟨17296341304437504,[4, 6, 2, 1, 5]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,0)]

def boxR14RL : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR14RLL : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR14RLL : FullHigh.Rule := .corner [⟨⟨48239454182327040,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨6521798551163392,[4, 6, 2, 1, 3]⟩,.terminal⟩,⟨⟨17296341304437504,[4, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14RLL : EfficientHigh.check ruleR14RLL boxR14RLL = true := by decide +kernel

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLL boxR14RLL).symm.trans geometryR14RLL) hit)

def boxR14RLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR14RLR : native3View.lookup (768,26285,2,0) = some boxR14RLR := by native_decide

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26285,2,0),boxR14RLR,exactR14RLR,hit⟩

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 6 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-12916323731298583,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR14RRL : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-12916323731298583,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR14RRL : FullHigh.Rule := .corner [⟨⟨48239454182327040,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨6521798551163392,[4, 6, 2, 1, 3]⟩,.terminal⟩,⟨⟨17296341304437504,[4, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR14RRL : EfficientHigh.check ruleR14RRL boxR14RRL = true := by decide +kernel

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRL boxR14RRL).symm.trans geometryR14RRL) hit)

def boxR14RRR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-10763603109415486,-8610882487532389),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

theorem exactR14RRR : native3View.lookup (768,26285,3,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26285,3,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 6 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 8 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 3 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,26285,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-21757574346970227,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR15L : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨48239454182327040,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨6521798551163392,[4, 6, 2, 1, 3]⟩,.terminal⟩,⟨⟨17296341304437504,[4, 6, 2, 1, 5]⟩,.terminal⟩] (.branch (0,1) .done (.branch (1,0) .done (.branch (1,3) .done .done)))

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,0)]

def boxR15RL : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-12916323731298583,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨48239454182327040,[4, 6, 2, 1]⟩,.terminal⟩,⟨⟨6521798551163392,[4, 6, 2, 1, 3]⟩,.terminal⟩,⟨⟨17296341304437504,[4, 6, 2, 1, 5]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-10763603109415486,-8610882487532389),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

theorem exactR15RLR : native3View.lookup (768,26285,4,0) = some boxR15RLR := by native_decide

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,26285,4,0),boxR15RLR,exactR15RLR,hit⟩

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(73100456770960552,75458536021636699),(343100530973379353,346637649849393573),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-10763603109415486,-8610882487532389),(-19037877553598949,-18357953355256130),(-12916323731298583,-8610882487532389),(-2719696793371279,0),(-2152720621883098,0)]

def ruleR15RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 11, 12, 4]⟩,(.cut 2 6 true (.side 10 true) .terminal .terminal)⟩] (.branch (2,1) (.branch (2,3) .done .done) .done)

theorem geometryR15RR : EfficientHigh.check ruleR15RR boxR15RR = true := by decide +kernel

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RR boxR15RR).symm.trans geometryR15RR) hit)

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 8 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 3 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,26285,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B150
