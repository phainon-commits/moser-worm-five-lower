import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0256B005
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(70742377520284405,75458536021636699),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]

def boxR00L : Box := [(70742377520284405,75458536021636699),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]

def boxR00LL : Box := [(70742377520284405,75458536021636699),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]

def ruleR00LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 5, 1, 4, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00LL : EfficientHigh.check ruleR00LL boxR00LL = true := by decide +kernel

theorem areaR00LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LL boxR00LL).symm.trans geometryR00LL) hit)

def boxR00LR : Box := [(70742377520284405,75458536021636699),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]

def boxR00LRL : Box := [(70742377520284405,75458536021636699),(113187804032455044,120262041784483484),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]

theorem exactR00LRL : native3View.lookup (256,3023,0,0) = some boxR00LRL := by native_decide

theorem areaR00LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,3023,0,0),boxR00LRL,exactR00LRL,hit⟩

def boxR00LRR : Box := [(70742377520284405,75458536021636699),(120262041784483484,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]

def ruleR00LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR00LRR : EfficientHigh.check ruleR00LRR boxR00LRR = true := by decide +kernel

theorem areaR00LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00LRR boxR00LRR).symm.trans geometryR00LRR) hit)

theorem areaR00LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00LR 1 hit with left | right
  · exact areaR00LRL p w left
  · exact areaR00LRR p w right

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00L 6 hit with left | right
  · exact areaR00LL p w left
  · exact areaR00LR p w right

def boxR00R : Box := [(70742377520284405,75458536021636699),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]

def boxR00RL : Box := [(70742377520284405,75458536021636699),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 5, 1, 4, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(70742377520284405,75458536021636699),(113187804032455044,127336279536511924),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]

def ruleR00RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 5, 10, 1, 7, 4, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 1 5 true (.side 7 true) .terminal .terminal))⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR00 5 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (256,3023,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(70742377520284405,75458536021636699),(141484755040568805,155633230544625685),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]

def boxR01L : Box := [(70742377520284405,75458536021636699),(141484755040568805,155633230544625685),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]

def boxR01LL : Box := [(70742377520284405,75458536021636699),(141484755040568805,155633230544625685),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]

def ruleR01LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR01LL : EfficientHigh.check ruleR01LL boxR01LL = true := by decide +kernel

theorem areaR01LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LL boxR01LL).symm.trans geometryR01LL) hit)

def boxR01LR : Box := [(70742377520284405,75458536021636699),(141484755040568805,155633230544625685),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]

def ruleR01LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 10, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01LR : EfficientHigh.check ruleR01LR boxR01LR = true := by decide +kernel

theorem areaR01LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01LR boxR01LR).symm.trans geometryR01LR) hit)

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01L 6 hit with left | right
  · exact areaR01LL p w left
  · exact areaR01LR p w right

def boxR01R : Box := [(70742377520284405,75458536021636699),(141484755040568805,155633230544625685),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]

def boxR01RL : Box := [(70742377520284405,75458536021636699),(141484755040568805,155633230544625685),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]

def ruleR01RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 5, 10, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal (.cut 2 5 true (.side 4 true) .terminal .terminal))⟩] .done

theorem geometryR01RL : EfficientHigh.check ruleR01RL boxR01RL = true := by decide +kernel

theorem areaR01RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RL boxR01RL).symm.trans geometryR01RL) hit)

def boxR01RR : Box := [(70742377520284405,75458536021636699),(141484755040568805,155633230544625685),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]

def ruleR01RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 10, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR01RR : EfficientHigh.check ruleR01RR boxR01RR = true := by decide +kernel

theorem areaR01RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01RR boxR01RR).symm.trans geometryR01RR) hit)

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01R 6 hit with left | right
  · exact areaR01RL p w left
  · exact areaR01RR p w right

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 5 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (256,3033,0,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,75458536021636699),(155633230544625685,169781706048682566),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]

def boxR02L : Box := [(70742377520284405,75458536021636699),(155633230544625685,169781706048682566),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 10, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (2,1) .done (.branch (0,1) .done .done)) .done)

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(70742377520284405,75458536021636699),(155633230544625685,169781706048682566),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-8610882487532389,-6458161865649292)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 0]⟩,.terminal⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 5 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (256,3033,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR03L : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR03LL : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR03LLL : Box := [(66026219018932111,70742377520284405),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR03LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 5, 1]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))

theorem geometryR03LLL : EfficientHigh.check ruleR03LLL boxR03LLL = true := by decide +kernel

theorem areaR03LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03LLL boxR03LLL).symm.trans geometryR03LLL) hit)

def boxR03LLR : Box := [(66026219018932111,70742377520284405),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

theorem exactR03LLR : native3View.lookup (256,3100,0,0) = some boxR03LLR := by native_decide

theorem areaR03LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,3100,0,0),boxR03LLR,exactR03LLR,hit⟩

theorem areaR03LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LL 1 hit with left | right
  · exact areaR03LLL p w left
  · exact areaR03LLR p w right

def boxR03LR : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR03LRL : Box := [(66026219018932111,70742377520284405),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

theorem exactR03LRL : native3View.lookup (256,3100,1,0) = some boxR03LRL := by native_decide

theorem areaR03LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,3100,1,0),boxR03LRL,exactR03LRL,hit⟩

def boxR03LRR : Box := [(66026219018932111,70742377520284405),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

theorem exactR03LRR : native3View.lookup (256,3100,2,0) = some boxR03LRR := by native_decide

theorem areaR03LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,3100,2,0),boxR03LRR,exactR03LRR,hit⟩

theorem areaR03LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03LR 1 hit with left | right
  · exact areaR03LRL p w left
  · exact areaR03LRR p w right

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03L 6 hit with left | right
  · exact areaR03LL p w left
  · exact areaR03LR p w right

def boxR03R : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR03RL : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 5, 1]⟩,.terminal⟩] (.branch (1,1) .done .done)

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 2, 5, 10, 1, 6]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 6 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 5 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (256,3100,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(66026219018932111,70742377520284405),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR04L : Box := [(66026219018932111,70742377520284405),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR04LL : Box := [(66026219018932111,70742377520284405),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def boxR04LLL : Box := [(66026219018932111,70742377520284405),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

theorem exactR04LLL : native3View.lookup (256,3100,3,0) = some boxR04LLL := by native_decide

theorem areaR04LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,3100,3,0),boxR04LLL,exactR04LLL,hit⟩

def boxR04LLR : Box := [(66026219018932111,70742377520284405),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR04LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 1]⟩,.terminal⟩] .done

theorem geometryR04LLR : EfficientHigh.check ruleR04LLR boxR04LLR = true := by decide +kernel

theorem areaR04LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LLR boxR04LLR).symm.trans geometryR04LLR) hit)

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04LL 1 hit with left | right
  · exact areaR04LLL p w left
  · exact areaR04LLR p w right

def boxR04LR : Box := [(66026219018932111,70742377520284405),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 10, 1, 6]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) .done (.branch (1,3) (.branch (0,1) .done .done) .done)))

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 6 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(66026219018932111,70742377520284405),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-6458161865649292,-4305441243766195)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 5 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (256,3100,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(70742377520284405,75458536021636699),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR05L : Box := [(70742377520284405,75458536021636699),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR05LL : Box := [(70742377520284405,75458536021636699),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def boxR05LLL : Box := [(70742377520284405,75458536021636699),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR05LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 5, 1, 3, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05LLL : EfficientHigh.check ruleR05LLL boxR05LLL = true := by decide +kernel

theorem areaR05LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LLL boxR05LLL).symm.trans geometryR05LLL) hit)

def boxR05LLR : Box := [(70742377520284405,75458536021636699),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

theorem exactR05LLR : native3View.lookup (256,3101,0,0) = some boxR05LLR := by native_decide

theorem areaR05LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,3101,0,0),boxR05LLR,exactR05LLR,hit⟩

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05LL 1 hit with left | right
  · exact areaR05LLL p w left
  · exact areaR05LLR p w right

def boxR05LR : Box := [(70742377520284405,75458536021636699),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 6, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 6 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(70742377520284405,75458536021636699),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-6458161865649292,-4305441243766195)]

def ruleR05R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 6, 4]⟩,.terminal⟩] (.branch (1,1) .done (.branch (1,0) .done .done))

theorem geometryR05R : EfficientHigh.check ruleR05R boxR05R = true := by decide +kernel

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05R boxR05R).symm.trans geometryR05R) hit)

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 5 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (256,3101,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR06L : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR06LL : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR06LLL : Box := [(66026219018932111,70742377520284405),(141484755040568805,148558992792597245),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR06LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 0]⟩,(.rotate 2 .terminal)⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,0) .done .done) .done))

theorem geometryR06LLL : EfficientHigh.check ruleR06LLL boxR06LLL = true := by decide +kernel

theorem areaR06LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LLL boxR06LLL).symm.trans geometryR06LLL) hit)

def boxR06LLR : Box := [(66026219018932111,70742377520284405),(148558992792597245,155633230544625685),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

theorem exactR06LLR : native3View.lookup (256,3119,0,0) = some boxR06LLR := by native_decide

theorem areaR06LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,3119,0,0),boxR06LLR,exactR06LLR,hit⟩

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06LL 1 hit with left | right
  · exact areaR06LLL p w left
  · exact areaR06LLR p w right

def boxR06LR : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 6 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR06RL : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4, 0]⟩,(.rotate 2 .terminal)⟩] (.branch (1,1) .done .done)

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR06RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 5, 10, 1, 6, 4, 0]⟩,(.cut 3 7 true (.side 10 true) .terminal (.cut 2 5 true (.side 8 true) .terminal .terminal))⟩] .done

theorem geometryR06RR : EfficientHigh.check ruleR06RR boxR06RR = true := by decide +kernel

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RR boxR06RR).symm.trans geometryR06RR) hit)

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 6 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 5 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (256,3119,0,0) = some boxR06 := by native_decide

def boxR07 : Box := [(66026219018932111,70742377520284405),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR07L : Box := [(66026219018932111,70742377520284405),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR07LL : Box := [(66026219018932111,70742377520284405),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR07LLL : Box := [(66026219018932111,70742377520284405),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

theorem exactR07LLL : native3View.lookup (256,3119,1,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,3119,1,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(66026219018932111,70742377520284405),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR07LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 0]⟩,.terminal⟩] .done

theorem geometryR07LLR : EfficientHigh.check ruleR07LLR boxR07LLR = true := by decide +kernel

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LLR boxR07LLR).symm.trans geometryR07LLR) hit)

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 1 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(66026219018932111,70742377520284405),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR07LRL : Box := [(66026219018932111,70742377520284405),(155633230544625685,162707468296654125),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR07LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 10, 1, 6, 4, 0]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (2,1) .done (.branch (1,1) (.branch (2,3) .done (.branch (0,1) .done (.branch (0,0) (.branch (1,0) .done (.branch (0,3) .done .done)) .done))) .done))

theorem geometryR07LRL : EfficientHigh.check ruleR07LRL boxR07LRL = true := by decide +kernel

theorem areaR07LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRL boxR07LRL).symm.trans geometryR07LRL) hit)

def boxR07LRR : Box := [(66026219018932111,70742377520284405),(162707468296654125,169781706048682566),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR07LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 6, 4]⟩,.terminal⟩] .done

theorem geometryR07LRR : EfficientHigh.check ruleR07LRR boxR07LRR = true := by decide +kernel

theorem areaR07LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LRR boxR07LRR).symm.trans geometryR07LRR) hit)

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LR 1 hit with left | right
  · exact areaR07LRL p w left
  · exact areaR07LRR p w right

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 6 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(66026219018932111,70742377520284405),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def boxR07RL : Box := [(66026219018932111,70742377520284405),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR07RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 1, 4, 0]⟩,.terminal⟩] (.branch (1,1) .done (.branch (0,1) (.branch (1,3) (.branch (2,0) .done (.branch (1,0) .done .done)) .done) .done))

theorem geometryR07RL : EfficientHigh.check ruleR07RL boxR07RL = true := by decide +kernel

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RL boxR07RL).symm.trans geometryR07RL) hit)

def boxR07RR : Box := [(66026219018932111,70742377520284405),(155633230544625685,169781706048682566),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-5439393586742557),(-8610882487532389,-4305441243766195)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 6, 4, 0]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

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

theorem source_R07 : hybridView.lookup (256,3119,1,0) = some boxR07 := by native_decide

def boxR08 : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR08L : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR08LL : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR08LLL : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR08LLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 2, 1, 12]⟩,.terminal⟩] .done

theorem geometryR08LLL : EfficientHigh.check ruleR08LLL boxR08LLL = true := by decide +kernel

theorem areaR08LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LLL boxR08LLL).symm.trans geometryR08LLL) hit)

def boxR08LLR : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

theorem exactR08LLR : native3View.lookup (256,3287,0,0) = some boxR08LLR := by native_decide

theorem areaR08LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,3287,0,0),boxR08LLR,exactR08LLR,hit⟩

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08LL 4 hit with left | right
  · exact areaR08LLL p w left
  · exact areaR08LLR p w right

def boxR08LR : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 12]⟩,.terminal⟩] (.branch (0,1) .done (.branch (2,1) (.branch (0,3) (.branch (0,0) (.branch (2,3) .done (.branch (1,1) .done .done)) .done) .done) .done))

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 3 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR08RL : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-12916323731298583,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR08RLL : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-12916323731298583,-10763603109415486),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR08RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 2, 1, 6, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR08RLL : EfficientHigh.check ruleR08RLL boxR08RLL = true := by decide +kernel

theorem areaR08RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RLL boxR08RLL).symm.trans geometryR08RLL) hit)

def boxR08RLR : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-10763603109415486,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

theorem exactR08RLR : native3View.lookup (256,3287,1,0) = some boxR08RLR := by native_decide

theorem areaR08RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,3287,1,0),boxR08RLR,exactR08RLR,hit⟩

theorem areaR08RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08RL 4 hit with left | right
  · exact areaR08RLL p w left
  · exact areaR08RLR p w right

def boxR08RR : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR08RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 6, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR08RR : EfficientHigh.check ruleR08RR boxR08RR = true := by decide +kernel

theorem areaR08RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08RR boxR08RR).symm.trans geometryR08RR) hit)

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08R 3 hit with left | right
  · exact areaR08RL p w left
  · exact areaR08RR p w right

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 6 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (256,3287,0,0) = some boxR08 := by native_decide

def boxR09 : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR09L : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR09LL : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR09LLL : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

theorem exactR09LLL : native3View.lookup (256,3287,2,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,3287,2,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 5, 1, 3]⟩,(.cut 0 3 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 4 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR09LRL : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

theorem exactR09LRL : native3View.lookup (256,3287,3,0) = some boxR09LRL := by native_decide

theorem areaR09LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,3287,3,0),boxR09LRL,exactR09LRL,hit⟩

def boxR09LRR : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR09LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR09LRR : EfficientHigh.check ruleR09LRR boxR09LRR = true := by decide +kernel

theorem areaR09LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LRR boxR09LRR).symm.trans geometryR09LRR) hit)

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LR 4 hit with left | right
  · exact areaR09LRL p w left
  · exact areaR09LRR p w right

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 3 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR09RL : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR09RLL : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

theorem exactR09RLL : native3View.lookup (256,3287,4,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,3287,4,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

theorem exactR09RLR : native3View.lookup (256,3287,5,0) = some boxR09RLR := by native_decide

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,3287,5,0),boxR09RLR,exactR09RLR,hit⟩

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 4 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR09RRL : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

theorem exactR09RRL : native3View.lookup (256,3287,6,0) = some boxR09RRL := by native_decide

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,3287,6,0),boxR09RRL,exactR09RRL,hit⟩

def boxR09RRR : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

theorem exactR09RRR : native3View.lookup (256,3287,7,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,3287,7,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 4 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 6 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (256,3287,1,0) = some boxR09 := by native_decide

def boxR10 : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR10L : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 3, 4]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-16318180760227671),(-4305441243766195,0),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR10RL : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR10RLL : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

theorem exactR10RLL : native3View.lookup (256,3287,8,0) = some boxR10RLL := by native_decide

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,3287,8,0),boxR10RLL,exactR10RLL,hit⟩

def boxR10RLR : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-21757574346970227,-19037877553598949),(-2152720621883098,0),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR10RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 10, 1, 3]⟩,(.rotate 5 .terminal)⟩] .done

theorem geometryR10RLR : EfficientHigh.check ruleR10RLR boxR10RLR = true := by decide +kernel

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLR boxR10RLR).symm.trans geometryR10RLR) hit)

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 4 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-4305441243766195,0),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR10RRL : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

theorem exactR10RRL : native3View.lookup (256,3287,9,0) = some boxR10RRL := by native_decide

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,3287,9,0),boxR10RRL,exactR10RRL,hit⟩

def boxR10RRR : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-2152720621883098,0),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR10RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR10RRR : EfficientHigh.check ruleR10RRR boxR10RRR = true := by decide +kernel

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRR boxR10RRR).symm.trans geometryR10RRR) hit)

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 4 hit with left | right
  · exact areaR10RRL p w left
  · exact areaR10RRR p w right

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10R 3 hit with left | right
  · exact areaR10RL p w left
  · exact areaR10RR p w right

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 6 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (256,3287,2,0) = some boxR10 := by native_decide

def boxR11 : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR11L : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 4]⟩,.terminal⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR11RL : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR11RLL : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-8610882487532389,-6458161865649292),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR11RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 6, 12]⟩,.terminal⟩] .done

theorem geometryR11RLL : EfficientHigh.check ruleR11RLL boxR11RLL = true := by decide +kernel

theorem areaR11RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLL boxR11RLL).symm.trans geometryR11RLL) hit)

def boxR11RLR : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-6458161865649292,-4305441243766195),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR11RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 3, 6, 4, 12]⟩,(.cut 1 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11RLR : EfficientHigh.check ruleR11RLR boxR11RLR = true := by decide +kernel

theorem areaR11RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RLR boxR11RLR).symm.trans geometryR11RLR) hit)

theorem areaR11RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11RL 4 hit with left | right
  · exact areaR11RLL p w left
  · exact areaR11RLR p w right

def boxR11RR : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-8610882487532389,-4305441243766195),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR11RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 1, 6, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR11RR : EfficientHigh.check ruleR11RR boxR11RR = true := by decide +kernel

theorem areaR11RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11RR boxR11RR).symm.trans geometryR11RR) hit)

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11R 3 hit with left | right
  · exact areaR11RL p w left
  · exact areaR11RR p w right

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 6 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (256,3287,3,0) = some boxR11 := by native_decide

def boxR12 : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-19037877553598949,-16318180760227671),(-17221764975064777,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR12L : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 3, 4, 12]⟩,(.cut 0 3 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-16318180760227671,-10878787173485114),(-4305441243766195,0),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR12RL : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-4305441243766195,0),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def boxR12RLL : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-4305441243766195,-2152720621883098),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR12RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12RLL : EfficientHigh.check ruleR12RLL boxR12RLL = true := by decide +kernel

theorem areaR12RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLL boxR12RLL).symm.trans geometryR12RLL) hit)

def boxR12RLR : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-16318180760227671,-13598483966856393),(-2152720621883098,0),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR12RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 10, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR12RLR : EfficientHigh.check ruleR12RLR boxR12RLR = true := by decide +kernel

theorem areaR12RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RLR boxR12RLR).symm.trans geometryR12RLR) hit)

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12RL 4 hit with left | right
  · exact areaR12RLL p w left
  · exact areaR12RLR p w right

def boxR12RR : Box := [(66026219018932111,75458536021636699),(152096111668611465,155633230544625685),(0,3537118876014220),(-13598483966856393,-10878787173485114),(-4305441243766195,0),(-19037877553598949,-16318180760227671),(-12916323731298583,-8610882487532389),(-6799241983428197,-5439393586742557),(-2152720621883098,0)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 10, 1, 3, 4, 12]⟩,(.cut 0 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR12RR : EfficientHigh.check ruleR12RR boxR12RR = true := by decide +kernel

theorem areaR12RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RR boxR12RR).symm.trans geometryR12RR) hit)

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12R 3 hit with left | right
  · exact areaR12RL p w left
  · exact areaR12RR p w right

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 6 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (256,3287,4,0) = some boxR12 := by native_decide

def boxR13 : Box := [(66026219018932111,68384298269608258),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]

def boxR13L : Box := [(66026219018932111,68384298269608258),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]

def boxR13LL : Box := [(66026219018932111,68384298269608258),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]

def ruleR13LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 2, 1]⟩,.terminal⟩] .done

theorem geometryR13LL : EfficientHigh.check ruleR13LL boxR13LL = true := by decide +kernel

theorem areaR13LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LL boxR13LL).symm.trans geometryR13LL) hit)

def boxR13LR : Box := [(66026219018932111,68384298269608258),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]

def ruleR13LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 1, 6]⟩,.terminal⟩] (.branch (1,3) .done .done)

theorem geometryR13LR : EfficientHigh.check ruleR13LR boxR13LR = true := by decide +kernel

theorem areaR13LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13LR boxR13LR).symm.trans geometryR13LR) hit)

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13L 5 hit with left | right
  · exact areaR13LL p w left
  · exact areaR13LR p w right

def boxR13R : Box := [(66026219018932111,68384298269608258),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-11839963420357035,-10763603109415486),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 7, 8, 1, 6]⟩,(.cut 3 5 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 1 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (256,3328,0,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73100456770960552,75458536021636699),(155633230544625685,169781706048682566),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-12916323731298583,-11839963420357035),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]

def boxR14L : Box := [(73100456770960552,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-12916323731298583,-11839963420357035),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]

def boxR14LL : Box := [(73100456770960552,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-12916323731298583,-11839963420357035),(-21757574346970227,-19037877553598949),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]

def ruleR14LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 7, 8, 2, 1, 6, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] .done

theorem geometryR14LL : EfficientHigh.check ruleR14LL boxR14LL = true := by decide +kernel

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LL boxR14LL).symm.trans geometryR14LL) hit)

def boxR14LR : Box := [(73100456770960552,75458536021636699),(155633230544625685,162707468296654125),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-12916323731298583,-11839963420357035),(-19037877553598949,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]

def ruleR14LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 1, 6, 0]⟩,(.cut 1 4 true (.side 8 true) .terminal .terminal)⟩] (.branch (1,3) (.branch (2,0) .done .done) .done)

theorem geometryR14LR : EfficientHigh.check ruleR14LR boxR14LR = true := by decide +kernel

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LR boxR14LR).symm.trans geometryR14LR) hit)

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 5 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(73100456770960552,75458536021636699),(162707468296654125,169781706048682566),(7074237752028440,10611356628042660),(-21757574346970227,-20397725950284588),(-12916323731298583,-11839963420357035),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-6799241983428197,-5439393586742557),(-4305441243766195,-3229080932824647)]

def ruleR14R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[4, 9, 8, 1, 6]⟩,.terminal⟩] .done

theorem geometryR14R : EfficientHigh.check ruleR14R boxR14R = true := by decide +kernel

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14R boxR14R).symm.trans geometryR14R) hit)

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 1 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (256,3385,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-21757574346970227,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098)]

def boxR15L : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098)]

def boxR15LL : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098)]

def boxR15LLL : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098)]

theorem exactR15LLL : native3View.lookup (256,3473,0,0) = some boxR15LLL := by native_decide

theorem areaR15LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,3473,0,0),boxR15LLL,exactR15LLL,hit⟩

def boxR15LLR : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098)]

theorem exactR15LLR : native3View.lookup (256,3473,1,0) = some boxR15LLR := by native_decide

theorem areaR15LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,3473,1,0),boxR15LLR,exactR15LLR,hit⟩

theorem areaR15LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15LL 6 hit with left | right
  · exact areaR15LLL p w left
  · exact areaR15LLR p w right

def boxR15LR : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098)]

def boxR15LRL : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-17221764975064777,-12916323731298583),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098)]

def ruleR15LRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15LRL : EfficientHigh.check ruleR15LRL boxR15LRL = true := by decide +kernel

theorem areaR15LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15LRL boxR15LRL).symm.trans geometryR15LRL) hit)

def boxR15LRR : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-21757574346970227,-16318180760227671),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098)]

theorem exactR15LRR : native3View.lookup (256,3473,2,0) = some boxR15LRR := by native_decide

theorem areaR15LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,3473,2,0),boxR15LRR,exactR15LRR,hit⟩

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

def boxR15R : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098)]

def boxR15RL : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098)]

def boxR15RLL : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098)]

def ruleR15RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 4]⟩,.terminal⟩] .done

theorem geometryR15RLL : EfficientHigh.check ruleR15RLL boxR15RLL = true := by decide +kernel

theorem areaR15RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLL boxR15RLL).symm.trans geometryR15RLL) hit)

def boxR15RLR : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-8610882487532389,-4305441243766195),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098)]

def ruleR15RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 2, 5, 1, 11, 6, 4]⟩,(.cut 3 7 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) .done .done)

theorem geometryR15RLR : EfficientHigh.check ruleR15RLR boxR15RLR = true := by decide +kernel

theorem areaR15RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RLR boxR15RLR).symm.trans geometryR15RLR) hit)

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RL 6 hit with left | right
  · exact areaR15RLL p w left
  · exact areaR15RLR p w right

def boxR15RR : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-8610882487532389),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098)]

def boxR15RRL : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-17221764975064777,-12916323731298583),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098)]

def ruleR15RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[9, 8, 5, 1, 3, 4]⟩,.terminal⟩] .done

theorem geometryR15RRL : EfficientHigh.check ruleR15RRL boxR15RRL = true := by decide +kernel

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RRL boxR15RRL).symm.trans geometryR15RRL) hit)

def boxR15RRR : Box := [(66026219018932111,70742377520284405),(141484755040568805,155633230544625685),(7074237752028440,14148475504056880),(-21757574346970227,-19037877553598949),(-4305441243766195,0),(-16318180760227671,-10878787173485114),(-12916323731298583,-8610882487532389),(-8159090380113836,-6799241983428197),(-4305441243766195,-2152720621883098)]

theorem exactR15RRR : native3View.lookup (256,3473,3,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(256,3473,3,0),boxR15RRR,exactR15RRR,hit⟩

theorem areaR15RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15RR 6 hit with left | right
  · exact areaR15RRL p w left
  · exact areaR15RRR p w right

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15R 4 hit with left | right
  · exact areaR15RL p w left
  · exact areaR15RR p w right

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 5 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (256,3473,0,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0256B005
