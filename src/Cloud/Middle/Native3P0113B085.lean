import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0113B085
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(11558711371827932,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00L : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(0,3537118876014220),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(11558711371827932,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨28663098875050752,[7, 0, 2, 5, 1, 3]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13160381025966336,[7, 0, 8, 5, 1, 3]⟩,.terminal⟩,⟨⟨12239310326033664,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨11108777468092416,[7, 0, 8, 2, 5, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6886026342784768,[7, 0, 9, 5, 10, 3]⟩,.terminal⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(11558711371827932,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR00RL : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(11558711371827932,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR00RL : FullHigh.Rule := .corner [⟨⟨28663098875050752,[7, 0, 2, 5, 1, 3]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13160381025966336,[7, 0, 8, 5, 1, 3]⟩,.terminal⟩,⟨⟨12239310326033664,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨11108777468092416,[7, 0, 8, 2, 5, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6886026342784768,[7, 0, 9, 5, 10, 3]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR00RL : EfficientHigh.check ruleR00RL boxR00RL = true := by decide +kernel

theorem areaR00RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RL boxR00RL).symm.trans geometryR00RL) hit)

def boxR00RR : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(11558711371827932,12238635570170752),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def boxR00RRL : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(11558711371827932,12238635570170752),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-2152720621883098,-1076360310941549)]

theorem exactR00RRL : native3View.lookup (113,2159,0,0) = some boxR00RRL := by native_decide

theorem areaR00RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2159,0,0),boxR00RRL,exactR00RRL,hit⟩

def boxR00RRR : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(11558711371827932,12238635570170752),(-12378143575827809,-11839963420357035),(4079545190056917,5439393586742556),(-1076360310941549,0)]

def ruleR00RRR : FullHigh.Rule := .corner [⟨⟨28663098875050752,[7, 0, 2, 5, 1, 3]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨13160381025966336,[7, 0, 8, 5, 1, 3]⟩,.terminal⟩,⟨⟨12239310326033664,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨11108777468092416,[7, 0, 8, 2, 5, 3]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩,⟨⟨6886026342784768,[7, 0, 9, 5, 10, 3]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) .done .done) .done)

theorem geometryR00RRR : EfficientHigh.check ruleR00RRR boxR00RRR = true := by decide +kernel

theorem areaR00RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00RRR boxR00RRR).symm.trans geometryR00RRR) hit)

theorem areaR00RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00RR 8 hit with left | right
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

theorem source_R00 : hybridView.lookup (113,2159,1,0) = some boxR00 := by native_decide

def boxR01 : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(11558711371827932,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR01L : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(11558711371827932,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨23866485697934080,[7, 0, 8, 2, 5, 1, 3]⟩,(.cut 1 5 true (.side 8 true) .terminal .terminal)⟩,⟨⟨11497076072594432,[7, 0, 9, 2, 5, 10, 3]⟩,(.cut 1 5 true (.side 9 true) .terminal .terminal)⟩,⟨⟨3930047281878528,[0, 5, 1, 3, 7]⟩,.terminal⟩,⟨⟨11950905715192832,[7, 0, 2, 5, 1, 3]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩,⟨⟨15337881778746368,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨5475197491581696,[0, 5, 3, 11, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (1,0) (.branch (0,1) .done (.branch (1,3) (.branch (0,0) .done (.branch (0,3) .done .done)) .done)) .done) .done)

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(11558711371827932,12238635570170752),(-12378143575827809,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (113,2160,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(70742377520284405,71921417145622478),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(12238635570170752,12918559768513571),(-12916323731298583,-12378143575827809),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(70742377520284405,71921417145622478),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(12238635570170752,12918559768513571),(-12916323731298583,-12378143575827809),(2719696793371278,4079545190056917),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 7, 12]⟩,(.cut 1 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(70742377520284405,71921417145622478),(84890853024341283,86659412462348393),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9149062643003164,-8610882487532389),(12238635570170752,12918559768513571),(-12916323731298583,-12378143575827809),(4079545190056917,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 3, 7, 12]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 7 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (113,2169,1,0) = some boxR02 := by native_decide

def boxR03 : Box := [(73100456770960552,75458536021636699),(84890853024341283,86659412462348393),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(73100456770960552,75458536021636699),(84890853024341283,86659412462348393),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-4305441243766195,-3229080932824647)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 11, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(73100456770960552,75458536021636699),(84890853024341283,86659412462348393),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def boxR03RL : Box := [(73100456770960552,75458536021636699),(84890853024341283,86659412462348393),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def boxR03RLL : Box := [(73100456770960552,75458536021636699),(84890853024341283,86659412462348393),(7074237752028440,8842797190035550),(17678029156913308,18357953355256127),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

theorem exactR03RLL : native3View.lookup (113,2185,0,0) = some boxR03RLL := by native_decide

theorem areaR03RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2185,0,0),boxR03RLL,exactR03RLL,hit⟩

def boxR03RLR : Box := [(73100456770960552,75458536021636699),(84890853024341283,86659412462348393),(7074237752028440,8842797190035550),(18357953355256127,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

theorem exactR03RLR : native3View.lookup (113,2185,1,0) = some boxR03RLR := by native_decide

theorem areaR03RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2185,1,0),boxR03RLR,exactR03RLR,hit⟩

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RL 3 hit with left | right
  · exact areaR03RLL p w left
  · exact areaR03RLR p w right

def boxR03RR : Box := [(73100456770960552,75458536021636699),(84890853024341283,86659412462348393),(8842797190035550,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-3229080932824647,-2152720621883098)]

def ruleR03RR : FullHigh.Rule := .corner [⟨⟨60420086884809984,[0, 5, 10, 11, 7]⟩,.terminal⟩,⟨⟨11637507153117952,[7, 0, 9, 5, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR03RR : EfficientHigh.check ruleR03RR boxR03RR = true := by decide +kernel

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RR boxR03RR).symm.trans geometryR03RR) hit)

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 2 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 8 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (113,2185,0,0) = some boxR03 := by native_decide

def boxR04 : Box := [(73100456770960552,75458536021636699),(84890853024341283,86659412462348393),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-2152720621883098,0)]

def boxR04L : Box := [(73100456770960552,75458536021636699),(84890853024341283,86659412462348393),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def boxR04LL : Box := [(73100456770960552,75458536021636699),(84890853024341283,86659412462348393),(7074237752028440,8842797190035550),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR04LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 5, 10, 11, 7, 12]⟩,(.rotate 1 .terminal)⟩] (.branch (2,1) (.branch (2,0) (.branch (1,3) .done .done) .done) .done)

theorem geometryR04LL : EfficientHigh.check ruleR04LL boxR04LL = true := by decide +kernel

theorem areaR04LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LL boxR04LL).symm.trans geometryR04LL) hit)

def boxR04LR : Box := [(73100456770960552,75458536021636699),(84890853024341283,86659412462348393),(8842797190035550,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-2152720621883098,-1076360310941549)]

def ruleR04LR : FullHigh.Rule := .corner [⟨⟨60420086884809984,[0, 5, 10, 11, 7]⟩,.terminal⟩,⟨⟨11637507153117952,[7, 0, 9, 5, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩] .done

theorem geometryR04LR : EfficientHigh.check ruleR04LR boxR04LR = true := by decide +kernel

theorem areaR04LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04LR boxR04LR).symm.trans geometryR04LR) hit)

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04L 2 hit with left | right
  · exact areaR04LL p w left
  · exact areaR04LR p w right

def boxR04R : Box := [(73100456770960552,75458536021636699),(84890853024341283,86659412462348393),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-1076360310941549,0)]

def ruleR04R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 3, 11, 7, 12]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04R : EfficientHigh.check ruleR04R boxR04R = true := by decide +kernel

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04R boxR04R).symm.trans geometryR04R) hit)

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 8 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (113,2185,1,0) = some boxR04 := by native_decide

def boxR05 : Box := [(73100456770960552,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR05L : Box := [(73100456770960552,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR05LL : Box := [(73100456770960552,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05LL : FullHigh.Rule := .corner [⟨⟨33868647469411328,[7, 0, 8, 2, 5, 1, 3]⟩,.terminal⟩,⟨⟨1204515489125120,[7, 0, 8, 2, 5, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3602766154511104,[7, 0, 2, 5, 1, 3]⟩,.terminal⟩,⟨⟨19011671104177152,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨5905036765392384,[0, 9, 5, 11, 7]⟩,.terminal⟩,⟨⟨8464957055310848,[7, 0, 9, 2, 5, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (1,3) .done .done) .done) .done)

theorem geometryR05LL : EfficientHigh.check ruleR05LL boxR05LL = true := by decide +kernel

theorem areaR05LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LL boxR05LL).symm.trans geometryR05LL) hit)

def boxR05LR : Box := [(73100456770960552,75458536021636699),(86659412462348393,88427971900355503),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR05LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 11, 7]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR05LR : EfficientHigh.check ruleR05LR boxR05LR = true := by decide +kernel

theorem areaR05LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05LR boxR05LR).symm.trans geometryR05LR) hit)

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05L 2 hit with left | right
  · exact areaR05LL p w left
  · exact areaR05LR p w right

def boxR05R : Box := [(73100456770960552,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RL : Box := [(73100456770960552,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RLL : Box := [(73100456770960552,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR05RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 5 true) .terminal .terminal)⟩] (.branch (0,1) .done (.branch (2,3) (.branch (1,1) (.branch (1,0) (.branch (2,0) .done (.branch (2,1) .done .done)) .done) .done) .done))

theorem geometryR05RLL : EfficientHigh.check ruleR05RLL boxR05RLL = true := by decide +kernel

theorem areaR05RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLL boxR05RLL).symm.trans geometryR05RLL) hit)

def boxR05RLR : Box := [(73100456770960552,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-2152720621883098,0)]

def ruleR05RLR : FullHigh.Rule := .corner [⟨⟨33868647469411328,[7, 0, 8, 2, 5, 1, 3]⟩,.terminal⟩,⟨⟨1204515489125120,[7, 0, 8, 2, 5, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3602766154511104,[7, 0, 2, 5, 1, 3]⟩,.terminal⟩,⟨⟨19011671104177152,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨5905036765392384,[0, 9, 5, 11, 7]⟩,.terminal⟩,⟨⟨8464957055310848,[7, 0, 9, 2, 5, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (1,3) (.branch (0,3) (.branch (0,0) .done .done) .done) .done) .done) .done)

theorem geometryR05RLR : EfficientHigh.check ruleR05RLR boxR05RLR = true := by decide +kernel

theorem areaR05RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RLR boxR05RLR).symm.trans geometryR05RLR) hit)

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RL 7 hit with left | right
  · exact areaR05RLL p w left
  · exact areaR05RLR p w right

def boxR05RR : Box := [(73100456770960552,75458536021636699),(86659412462348393,88427971900355503),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR05RRL : Box := [(73100456770960552,75458536021636699),(86659412462348393,88427971900355503),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(2719696793371278,4079545190056917),(-2152720621883098,0)]

def ruleR05RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 3, 11, 7]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR05RRL : EfficientHigh.check ruleR05RRL boxR05RRL = true := by decide +kernel

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRL boxR05RRL).symm.trans geometryR05RRL) hit)

def boxR05RRR : Box := [(73100456770960552,75458536021636699),(86659412462348393,88427971900355503),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(4079545190056917,5439393586742556),(-2152720621883098,0)]

theorem exactR05RRR : native3View.lookup (113,2187,1,0) = some boxR05RRR := by native_decide

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2187,1,0),boxR05RRR,exactR05RRR,hit⟩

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

theorem source_R05 : hybridView.lookup (113,2187,2,0) = some boxR05 := by native_decide

def boxR06 : Box := [(73100456770960552,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR06L : Box := [(73100456770960552,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR06LL : Box := [(73100456770960552,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR06LL : FullHigh.Rule := .corner [⟨⟨33868647469411328,[7, 0, 8, 2, 5, 1, 3]⟩,.terminal⟩,⟨⟨1204515489125120,[7, 0, 8, 2, 5, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3602766154511104,[7, 0, 2, 5, 1, 3]⟩,.terminal⟩,⟨⟨19011671104177152,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨5905036765392384,[0, 9, 5, 11, 7]⟩,.terminal⟩,⟨⟨8464957055310848,[7, 0, 9, 2, 5, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (1,3) .done .done) .done) .done)

theorem geometryR06LL : EfficientHigh.check ruleR06LL boxR06LL = true := by decide +kernel

theorem areaR06LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LL boxR06LL).symm.trans geometryR06LL) hit)

def boxR06LR : Box := [(73100456770960552,75458536021636699),(86659412462348393,88427971900355503),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR06LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 11, 7]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR06LR : EfficientHigh.check ruleR06LR boxR06LR = true := by decide +kernel

theorem areaR06LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06LR boxR06LR).symm.trans geometryR06LR) hit)

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06L 2 hit with left | right
  · exact areaR06LL p w left
  · exact areaR06LR p w right

def boxR06R : Box := [(73100456770960552,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR06RL : Box := [(73100456770960552,75458536021636699),(86659412462348393,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR06RL : FullHigh.Rule := .corner [⟨⟨33868647469411328,[7, 0, 8, 2, 5, 1, 3]⟩,.terminal⟩,⟨⟨1204515489125120,[7, 0, 8, 2, 5, 10, 11]⟩,(.cut 0 3 true (.side 0 true) .terminal .terminal)⟩,⟨⟨3602766154511104,[7, 0, 2, 5, 1, 3]⟩,.terminal⟩,⟨⟨19011671104177152,[0, 5, 3, 7, 12]⟩,.terminal⟩,⟨⟨5905036765392384,[0, 9, 5, 11, 7]⟩,.terminal⟩,⟨⟨8464957055310848,[7, 0, 9, 2, 5, 10, 1, 3]⟩,(.cut 0 4 true (.side 0 true) .terminal .terminal)⟩] (.branch (1,1) (.branch (1,0) (.branch (1,3) (.branch (0,3) (.branch (0,0) .done .done) .done) .done) .done) .done)

theorem geometryR06RL : EfficientHigh.check ruleR06RL boxR06RL = true := by decide +kernel

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RL boxR06RL).symm.trans geometryR06RL) hit)

def boxR06RR : Box := [(73100456770960552,75458536021636699),(86659412462348393,88427971900355503),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def boxR06RRL : Box := [(73100456770960552,75458536021636699),(86659412462348393,88427971900355503),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(5439393586742556,6799241983428195),(-2152720621883098,0)]

theorem exactR06RRL : native3View.lookup (113,2187,2,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2187,2,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(73100456770960552,75458536021636699),(86659412462348393,88427971900355503),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(12238635570170752,13598483966856391),(-12916323731298583,-11839963420357035),(6799241983428195,8159090380113834),(-2152720621883098,0)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 7 hit with left | right
  · exact areaR06RRL p w left
  · exact areaR06RRR p w right

theorem areaR06R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06R 2 hit with left | right
  · exact areaR06RL p w left
  · exact areaR06RR p w right

theorem areaR06 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06 8 hit with left | right
  · exact areaR06L p w left
  · exact areaR06R p w right

theorem source_R06 : hybridView.lookup (113,2187,4,0) = some boxR06 := by native_decide

def boxR07 : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR07L : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LL : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR07LLL : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(0,3537118876014220),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07LLL : native3View.lookup (113,2195,0,0) = some boxR07LLL := by native_decide

theorem areaR07LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2195,0,0),boxR07LLL,exactR07LLL,hit⟩

def boxR07LLR : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR07LLR : native3View.lookup (113,2195,1,0) = some boxR07LLR := by native_decide

theorem areaR07LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2195,1,0),boxR07LLR,exactR07LLR,hit⟩

theorem areaR07LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07LL 2 hit with left | right
  · exact areaR07LLL p w left
  · exact areaR07LLR p w right

def boxR07LR : Box := [(70742377520284405,73100456770960552),(88427971900355503,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR07LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR07LR : EfficientHigh.check ruleR07LR boxR07LR = true := by decide +kernel

theorem areaR07LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07LR boxR07LR).symm.trans geometryR07LR) hit)

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07L 1 hit with left | right
  · exact areaR07LL p w left
  · exact areaR07LR p w right

def boxR07R : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RL : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR07RLL : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(0,3537118876014220),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RLL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 1, 3, 7, 12]⟩,(.cut 1 4 true (.side 1 true) .terminal .terminal)⟩] .done

theorem geometryR07RLL : EfficientHigh.check ruleR07RLL boxR07RLL = true := by decide +kernel

theorem areaR07RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RLL boxR07RLL).symm.trans geometryR07RLL) hit)

def boxR07RLR : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR07RLR : native3View.lookup (113,2195,2,0) = some boxR07RLR := by native_decide

theorem areaR07RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2195,2,0),boxR07RLR,exactR07RLR,hit⟩

theorem areaR07RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07RL 2 hit with left | right
  · exact areaR07RLL p w left
  · exact areaR07RLR p w right

def boxR07RR : Box := [(70742377520284405,73100456770960552),(88427971900355503,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR07RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR07RR : EfficientHigh.check ruleR07RR boxR07RR = true := by decide +kernel

theorem areaR07RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07RR boxR07RR).symm.trans geometryR07RR) hit)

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

theorem source_R07 : hybridView.lookup (113,2195,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

def boxR08L : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def boxR08LL : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR08LL : EfficientHigh.check ruleR08LL boxR08LL = true := by decide +kernel

theorem areaR08LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LL boxR08LL).symm.trans geometryR08LL) hit)

def boxR08LR : Box := [(70742377520284405,73100456770960552),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR08LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR08LR : EfficientHigh.check ruleR08LR boxR08LR = true := by decide +kernel

theorem areaR08LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08LR boxR08LR).symm.trans geometryR08LR) hit)

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08L 1 hit with left | right
  · exact areaR08LL p w left
  · exact areaR08LR p w right

def boxR08R : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 11, 7, 12]⟩,(.cut 2 6 true (.side 1 true) .terminal .terminal)⟩] (.branch (2,3) (.branch (2,0) .done (.branch (1,3) .done .done)) .done)

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 8 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (113,2195,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR09L : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09LL : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR09LLL : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR09LLL : native3View.lookup (113,2195,3,0) = some boxR09LLL := by native_decide

theorem areaR09LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2195,3,0),boxR09LLL,exactR09LLL,hit⟩

def boxR09LLR : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 7]⟩,.terminal⟩] .done

theorem geometryR09LLR : EfficientHigh.check ruleR09LLR boxR09LLR = true := by decide +kernel

theorem areaR09LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LLR boxR09LLR).symm.trans geometryR09LLR) hit)

theorem areaR09LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09LL 2 hit with left | right
  · exact areaR09LLL p w left
  · exact areaR09LLR p w right

def boxR09LR : Box := [(70742377520284405,73100456770960552),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR09LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR09LR : EfficientHigh.check ruleR09LR boxR09LR = true := by decide +kernel

theorem areaR09LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09LR boxR09LR).symm.trans geometryR09LR) hit)

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09L 1 hit with left | right
  · exact areaR09LL p w left
  · exact areaR09LR p w right

def boxR09R : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09RL : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR09RLL : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR09RLL : native3View.lookup (113,2195,4,0) = some boxR09RLL := by native_decide

theorem areaR09RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2195,4,0),boxR09RLL,exactR09RLL,hit⟩

def boxR09RLR : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 5, 1, 3, 11, 7]⟩,(.cut 1 5 true (.side 5 true) .terminal .terminal)⟩] .done

theorem geometryR09RLR : EfficientHigh.check ruleR09RLR boxR09RLR = true := by decide +kernel

theorem areaR09RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RLR boxR09RLR).symm.trans geometryR09RLR) hit)

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RL 2 hit with left | right
  · exact areaR09RLL p w left
  · exact areaR09RLR p w right

def boxR09RR : Box := [(70742377520284405,73100456770960552),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR09RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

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
  rcases closedChildren_cover (nativeCoord p) boxR09 8 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (113,2195,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR10L : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 3, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(0,7074237752028440),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR10R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR10R : EfficientHigh.check ruleR10R boxR10R = true := by decide +kernel

theorem areaR10R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10R boxR10R).symm.trans geometryR10R) hit)

theorem areaR10 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10 8 hit with left | right
  · exact areaR10L p w left
  · exact areaR10R p w right

theorem source_R10 : hybridView.lookup (113,2195,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR11L : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def boxR11LL : Box := [(70742377520284405,73100456770960552),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR11LL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 10, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR11LL : EfficientHigh.check ruleR11LL boxR11LL = true := by decide +kernel

theorem areaR11LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LL boxR11LL).symm.trans geometryR11LL) hit)

def boxR11LR : Box := [(70742377520284405,73100456770960552),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR11LR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 3, 7]⟩,.terminal⟩] (.branch (1,1) (.branch (0,1) .done .done) .done)

theorem geometryR11LR : EfficientHigh.check ruleR11LR boxR11LR = true := by decide +kernel

theorem areaR11LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11LR boxR11LR).symm.trans geometryR11LR) hit)

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11L 1 hit with left | right
  · exact areaR11LL p w left
  · exact areaR11LR p w right

def boxR11R : Box := [(70742377520284405,73100456770960552),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(16318180760227669,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 8 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (113,2195,4,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR12L : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12LL : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12LLL : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(0,3537118876014220),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR12LLL : native3View.lookup (113,2199,0,0) = some boxR12LLL := by native_decide

theorem areaR12LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2199,0,0),boxR12LLL,exactR12LLL,hit⟩

def boxR12LLR : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR12LLR : native3View.lookup (113,2199,1,0) = some boxR12LLR := by native_decide

theorem areaR12LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2199,1,0),boxR12LLR,exactR12LLR,hit⟩

theorem areaR12LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12LL 2 hit with left | right
  · exact areaR12LLL p w left
  · exact areaR12LLR p w right

def boxR12LR : Box := [(73100456770960552,75458536021636699),(88427971900355503,91965090776369723),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR12LRL : Box := [(73100456770960552,75458536021636699),(88427971900355503,91965090776369723),(0,3537118876014220),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR12LRL : native3View.lookup (113,2199,2,0) = some boxR12LRL := by native_decide

theorem areaR12LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2199,2,0),boxR12LRL,exactR12LRL,hit⟩

def boxR12LRR : Box := [(73100456770960552,75458536021636699),(88427971900355503,91965090776369723),(3537118876014220,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR12LRR : native3View.lookup (113,2199,3,0) = some boxR12LRR := by native_decide

theorem areaR12LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2199,3,0),boxR12LRR,exactR12LRR,hit⟩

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

def boxR12R : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR12R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 1, 3, 7, 12]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] (.branch (2,3) .done (.branch (2,1) (.branch (1,1) (.branch (1,0) .done .done) .done) .done))

theorem geometryR12R : EfficientHigh.check ruleR12R boxR12R = true := by decide +kernel

theorem areaR12R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12R boxR12R).symm.trans geometryR12R) hit)

theorem areaR12 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR12 8 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (113,2199,0,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,0)]

def boxR13L : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(0,2719696793371278),(-2152720621883098,0)]

def ruleR13R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7, 12]⟩,(.cut 1 8 true (.side 2 true) (.cut 3 7 true (.side 3 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13R : EfficientHigh.check ruleR13R boxR13R = true := by decide +kernel

theorem areaR13R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13R boxR13R).symm.trans geometryR13R) hit)

theorem areaR13 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13 8 hit with left | right
  · exact areaR13L p w left
  · exact areaR13R p w right

theorem source_R13 : hybridView.lookup (113,2199,1,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,0)]

def boxR14L : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LL : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LLL : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14LLL : native3View.lookup (113,2199,4,0) = some boxR14LLL := by native_decide

theorem areaR14LLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2199,4,0),boxR14LLL,exactR14LLL,hit⟩

def boxR14LLR : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14LLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LLR : EfficientHigh.check ruleR14LLR boxR14LLR = true := by decide +kernel

theorem areaR14LLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LLR boxR14LLR).symm.trans geometryR14LLR) hit)

theorem areaR14LL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LL 2 hit with left | right
  · exact areaR14LLL p w left
  · exact areaR14LLR p w right

def boxR14LR : Box := [(73100456770960552,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def boxR14LRL : Box := [(73100456770960552,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

theorem exactR14LRL : native3View.lookup (113,2199,5,0) = some boxR14LRL := by native_decide

theorem areaR14LRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2199,5,0),boxR14LRL,exactR14LRL,hit⟩

def boxR14LRR : Box := [(73100456770960552,75458536021636699),(88427971900355503,91965090776369723),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-4305441243766195,-2152720621883098)]

def ruleR14LRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14LRR : EfficientHigh.check ruleR14LRR boxR14LRR = true := by decide +kernel

theorem areaR14LRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14LRR boxR14LRR).symm.trans geometryR14LRR) hit)

theorem areaR14LR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14LR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14LR 2 hit with left | right
  · exact areaR14LRL p w left
  · exact areaR14LRR p w right

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14L 1 hit with left | right
  · exact areaR14LL p w left
  · exact areaR14LR p w right

def boxR14R : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14RL : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14RLL : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR14RLL : native3View.lookup (113,2199,6,0) = some boxR14RLL := by native_decide

theorem areaR14RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2199,6,0),boxR14RLL,exactR14RLL,hit⟩

def boxR14RLR : Box := [(73100456770960552,75458536021636699),(84890853024341283,88427971900355503),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RLR : EfficientHigh.check ruleR14RLR boxR14RLR = true := by decide +kernel

theorem areaR14RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RLR boxR14RLR).symm.trans geometryR14RLR) hit)

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RL 2 hit with left | right
  · exact areaR14RLL p w left
  · exact areaR14RLR p w right

def boxR14RR : Box := [(73100456770960552,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def boxR14RRL : Box := [(73100456770960552,75458536021636699),(88427971900355503,91965090776369723),(7074237752028440,10611356628042660),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

theorem exactR14RRL : native3View.lookup (113,2199,7,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(113,2199,7,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(73100456770960552,75458536021636699),(88427971900355503,91965090776369723),(10611356628042660,14148475504056880),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(2719696793371278,5439393586742556),(-2152720621883098,0)]

def ruleR14RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 2, 5, 1, 3, 11, 7]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14RRR : EfficientHigh.check ruleR14RRR boxR14RRR = true := by decide +kernel

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RRR boxR14RRR).symm.trans geometryR14RRR) hit)

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 2 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 1 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (113,2199,2,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,0)]

def boxR15L : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-4305441243766195,-2152720621883098)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 3, 7]⟩,(.cut 0 3 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(73100456770960552,75458536021636699),(84890853024341283,91965090776369723),(0,7074237752028440),(17678029156913308,19037877553598947),(-9687242798473938,-8610882487532389),(10878787173485113,12238635570170752),(-11839963420357035,-10763603109415486),(5439393586742556,8159090380113834),(-2152720621883098,0)]

def ruleR15R : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 2, 5, 10, 11, 3, 7, 12]⟩,(.cut 3 7 true (.side 11 true) .terminal .terminal)⟩] .done

theorem geometryR15R : EfficientHigh.check ruleR15R boxR15R = true := by decide +kernel

theorem areaR15R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15R boxR15R).symm.trans geometryR15R) hit)

theorem areaR15 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (113,2199,3,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0113B085
