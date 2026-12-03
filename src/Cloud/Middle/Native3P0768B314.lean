import Dec03.DirectRoute
import Coverage.Historical.Snapshots.hybridView
import Coverage.Historical.Snapshots.native3View

open MoserWorm WormCoverage WormCoverage.Historical WormCoverage.Historical.Upstream
open WormCoverage.Historical.Later FifthStrict
namespace FifthStrict.CloudMiddle.Native3P0768B314
set_option maxRecDepth 131072
set_option maxHeartbeats 0
def boxR00 : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(0,7074237752028440),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR00L : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(0,3537118876014220),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR00L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR00L : EfficientHigh.check ruleR00L boxR00L = true := by decide +kernel

theorem areaR00L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00L boxR00L).symm.trans geometryR00L) hit)

def boxR00R : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR00R : FullHigh.Rule := .corner [⟨⟨5473448351913216,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27487032044189184,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1947484352777984,[6, 2, 7, 10, 1, 11, 5, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14207477352195328,[6, 2, 7, 10, 1, 3, 12, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨13430383904105472,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3089495120409856,[6, 2, 7, 10, 1, 11, 8, 12, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6422272912336896,[6, 2, 7, 1, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR00R : EfficientHigh.check ruleR00R boxR00R = true := by decide +kernel

theorem areaR00R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR00R boxR00R).symm.trans geometryR00R) hit)

theorem areaR00 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR00) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR00 2 hit with left | right
  · exact areaR00L p w left
  · exact areaR00R p w right

theorem source_R00 : hybridView.lookup (768,28380,0,0) = some boxR00 := by native_decide

def boxR01 : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(0,7074237752028440),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def boxR01L : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(0,3537118876014220),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 12]⟩,(.cut 2 5 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01L : EfficientHigh.check ruleR01L boxR01L = true := by decide +kernel

theorem areaR01L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01L boxR01L).symm.trans geometryR01L) hit)

def boxR01R : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-2152720621883098,0)]

def ruleR01R : FullHigh.Rule := .corner [⟨⟨5473448351913216,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27487032044189184,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1947484352777984,[6, 2, 7, 10, 1, 11, 5, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14207477352195328,[6, 2, 7, 10, 1, 3, 12, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨13430383904105472,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3089495120409856,[6, 2, 7, 10, 1, 11, 8, 12, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6422272912336896,[6, 2, 7, 1, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR01R : EfficientHigh.check ruleR01R boxR01R = true := by decide +kernel

theorem areaR01R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR01R boxR01R).symm.trans geometryR01R) hit)

theorem areaR01 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR01) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR01 2 hit with left | right
  · exact areaR01L p w left
  · exact areaR01R p w right

theorem source_R01 : hybridView.lookup (768,28380,1,0) = some boxR01 := by native_decide

def boxR02 : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(0,7074237752028440),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR02L : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(0,3537118876014220),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 10, 1, 12, 4]⟩,(.rotate 1 .terminal)⟩] .done

theorem geometryR02L : EfficientHigh.check ruleR02L boxR02L = true := by decide +kernel

theorem areaR02L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02L boxR02L).symm.trans geometryR02L) hit)

def boxR02R : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(3537118876014220,7074237752028440),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR02R : FullHigh.Rule := .corner [⟨⟨5473448351913216,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27487032044189184,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1947484352777984,[6, 2, 7, 10, 1, 11, 5, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14207477352195328,[6, 2, 7, 10, 1, 3, 12, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨13430383904105472,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3089495120409856,[6, 2, 7, 10, 1, 11, 8, 12, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6422272912336896,[6, 2, 7, 1, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR02R : EfficientHigh.check ruleR02R boxR02R = true := by decide +kernel

theorem areaR02R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR02R boxR02R).symm.trans geometryR02R) hit)

theorem areaR02 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR02) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR02 2 hit with left | right
  · exact areaR02L p w left
  · exact areaR02R p w right

theorem source_R02 : hybridView.lookup (768,28380,2,0) = some boxR02 := by native_decide

def boxR03 : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03L : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR03L : FullHigh.Rule := .corner [⟨⟨5473448351913216,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27487032044189184,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1947484352777984,[6, 2, 7, 10, 1, 11, 5, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14207477352195328,[6, 2, 7, 10, 1, 3, 12, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨13430383904105472,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3089495120409856,[6, 2, 7, 10, 1, 11, 8, 12, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6422272912336896,[6, 2, 7, 1, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR03L : EfficientHigh.check ruleR03L boxR03L = true := by decide +kernel

theorem areaR03L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03L boxR03L).symm.trans geometryR03L) hit)

def boxR03R : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RL : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR03RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03RL : EfficientHigh.check ruleR03RL boxR03RL = true := by decide +kernel

theorem areaR03RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RL boxR03RL).symm.trans geometryR03RL) hit)

def boxR03RR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR03RRL : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR03RRL : native3View.lookup (768,28380,0,0) = some boxR03RRL := by native_decide

theorem areaR03RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28380,0,0),boxR03RRL,exactR03RRL,hit⟩

def boxR03RRR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR03RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR03RRR : EfficientHigh.check ruleR03RRR boxR03RRR = true := by decide +kernel

theorem areaR03RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR03RRR boxR03RRR).symm.trans geometryR03RRR) hit)

theorem areaR03RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03RR 8 hit with left | right
  · exact areaR03RRL p w left
  · exact areaR03RRR p w right

theorem areaR03R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03R 7 hit with left | right
  · exact areaR03RL p w left
  · exact areaR03RR p w right

theorem areaR03 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR03) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR03 2 hit with left | right
  · exact areaR03L p w left
  · exact areaR03R p w right

theorem source_R03 : hybridView.lookup (768,28380,3,0) = some boxR03 := by native_decide

def boxR04 : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04L : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR04L : FullHigh.Rule := .corner [⟨⟨5473448351913216,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨27487032044189184,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1947484352777984,[6, 2, 7, 10, 1, 11, 5, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨14207477352195328,[6, 2, 7, 10, 1, 3, 12, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨13430383904105472,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3089495120409856,[6, 2, 7, 10, 1, 11, 8, 12, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨6422272912336896,[6, 2, 7, 1, 5, 4, 0, 9]⟩,(.cut 0 4 true (.side 2 true) .terminal .terminal)⟩] .done

theorem geometryR04L : EfficientHigh.check ruleR04L boxR04L = true := by decide +kernel

theorem areaR04L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04L boxR04L).symm.trans geometryR04L) hit)

def boxR04R : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR04RL : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR04RLL : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

theorem exactR04RLL : native3View.lookup (768,28380,1,0) = some boxR04RLL := by native_decide

theorem areaR04RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28380,1,0),boxR04RLL,exactR04RLL,hit⟩

def boxR04RLR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR04RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 6 .terminal)⟩] .done

theorem geometryR04RLR : EfficientHigh.check ruleR04RLR boxR04RLR = true := by decide +kernel

theorem areaR04RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RLR boxR04RLR).symm.trans geometryR04RLR) hit)

theorem areaR04RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04RL 8 hit with left | right
  · exact areaR04RLL p w left
  · exact areaR04RLR p w right

def boxR04RR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-15638256561884852,-14958332363542032),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR04RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR04RR : EfficientHigh.check ruleR04RR boxR04RR = true := by decide +kernel

theorem areaR04RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR04RR boxR04RR).symm.trans geometryR04RR) hit)

theorem areaR04R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04R 7 hit with left | right
  · exact areaR04RL p w left
  · exact areaR04RR p w right

theorem areaR04 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR04) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR04 2 hit with left | right
  · exact areaR04L p w left
  · exact areaR04R p w right

theorem source_R04 : hybridView.lookup (768,28380,4,0) = some boxR04 := by native_decide

def boxR05 : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05L : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR05L : FullHigh.Rule := .corner [⟨⟨41917559353934080,[10, 1, 11, 8, 5, 4, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 4 true) .terminal .terminal) (.cut 2 6 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9373376237030912,[2, 7, 10, 1, 11, 3, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9160488931036416,[7, 1, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5123406510635520,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2615270801723392,[7, 1, 11, 5, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3867492203567616,[6, 2, 7, 10, 1, 3, 12, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR05L : EfficientHigh.check ruleR05L boxR05L = true := by decide +kernel

theorem areaR05L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05L boxR05L).symm.trans geometryR05L) hit)

def boxR05R : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05RL : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR05RL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05RL : EfficientHigh.check ruleR05RL boxR05RL = true := by decide +kernel

theorem areaR05RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RL boxR05RL).symm.trans geometryR05RL) hit)

def boxR05RR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR05RRL : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-3229080932824647)]

theorem exactR05RRL : native3View.lookup (768,28381,0,0) = some boxR05RRL := by native_decide

theorem areaR05RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28381,0,0),boxR05RRL,exactR05RRL,hit⟩

def boxR05RRR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-3229080932824647,-2152720621883098)]

def ruleR05RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR05RRR : EfficientHigh.check ruleR05RRR boxR05RRR = true := by decide +kernel

theorem areaR05RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR05RRR boxR05RRR).symm.trans geometryR05RRR) hit)

theorem areaR05RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05RR 8 hit with left | right
  · exact areaR05RRL p w left
  · exact areaR05RRR p w right

theorem areaR05R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05R 7 hit with left | right
  · exact areaR05RL p w left
  · exact areaR05RR p w right

theorem areaR05 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR05) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR05 2 hit with left | right
  · exact areaR05L p w left
  · exact areaR05R p w right

theorem source_R05 : hybridView.lookup (768,28381,0,0) = some boxR05 := by native_decide

def boxR06 : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR06L : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(7074237752028440,10611356628042660),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR06L : FullHigh.Rule := .corner [⟨⟨41917559353934080,[10, 1, 11, 8, 5, 4, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 5 true) (.cut 1 5 true (.side 4 true) .terminal .terminal) (.cut 2 6 true (.side 10 true) .terminal .terminal))⟩,⟨⟨9373376237030912,[2, 7, 10, 1, 11, 3, 4, 0, 9, 6]⟩,(.cut 0 5 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨9160488931036416,[7, 1, 12, 0, 9, 6, 2]⟩,(.cut 1 5 true (.side 12 true) .terminal .terminal)⟩,⟨⟨5123406510635520,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨2615270801723392,[7, 1, 11, 5, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨3867492203567616,[6, 2, 7, 10, 1, 3, 12, 4, 0]⟩,(.cut 0 5 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR06L : EfficientHigh.check ruleR06L boxR06L = true := by decide +kernel

theorem areaR06L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06L boxR06L).symm.trans geometryR06L) hit)

def boxR06R : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR06RL : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR06RLL : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-3229080932824647)]

theorem exactR06RLL : native3View.lookup (768,28381,1,0) = some boxR06RLL := by native_decide

theorem areaR06RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28381,1,0),boxR06RLL,exactR06RLL,hit⟩

def boxR06RLR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-3229080932824647,-2152720621883098)]

def ruleR06RLR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,(.rotate 3 .terminal)⟩] .done

theorem geometryR06RLR : EfficientHigh.check ruleR06RLR boxR06RLR = true := by decide +kernel

theorem areaR06RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RLR boxR06RLR).symm.trans geometryR06RLR) hit)

theorem areaR06RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RL 8 hit with left | right
  · exact areaR06RLL p w left
  · exact areaR06RLR p w right

def boxR06RR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR06RRL : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-3229080932824647)]

theorem exactR06RRL : native3View.lookup (768,28381,2,0) = some boxR06RRL := by native_decide

theorem areaR06RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28381,2,0),boxR06RRL,exactR06RRL,hit⟩

def boxR06RRR : Box := [(74279496396298625,75458536021636699),(347521929568397128,348406209287400683),(10611356628042660,14148475504056880),(-16998104958570491,-16318180760227671),(-9687242798473938,-9149062643003164),(-14958332363542032,-13598483966856393),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-3229080932824647,-2152720621883098)]

def ruleR06RRR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR06RRR : EfficientHigh.check ruleR06RRR boxR06RRR = true := by decide +kernel

theorem areaR06RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR06RRR boxR06RRR).symm.trans geometryR06RRR) hit)

theorem areaR06RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR06RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR06RR 8 hit with left | right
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

theorem source_R06 : hybridView.lookup (768,28381,1,0) = some boxR06 := by native_decide

def boxR07 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR07L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR07L : EfficientHigh.check ruleR07L boxR07L = true := by decide +kernel

theorem areaR07L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07L boxR07L).symm.trans geometryR07L) hit)

def boxR07R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR07R : FullHigh.Rule := .corner [⟨⟨8512355814004224,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10190678536537856,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28410963056872448,[2, 7, 10, 1, 11, 8, 3, 5, 4, 0, 9, 6]⟩,(.cut 1 7 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal)) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11710666340572416,[12, 0, 9, 6, 2, 7, 1]⟩,(.cut 3 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11980331702734592,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1252598587206400,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR07R : EfficientHigh.check ruleR07R boxR07R = true := by decide +kernel

theorem areaR07R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR07R boxR07R).symm.trans geometryR07R) hit)

theorem areaR07 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR07) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR07 2 hit with left | right
  · exact areaR07L p w left
  · exact areaR07R p w right

theorem source_R07 : hybridView.lookup (768,28383,0,0) = some boxR07 := by native_decide

def boxR08 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR08L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR08L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 6 true) .terminal .terminal)⟩] .done

theorem geometryR08L : EfficientHigh.check ruleR08L boxR08L = true := by decide +kernel

theorem areaR08L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08L boxR08L).symm.trans geometryR08L) hit)

def boxR08R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR08R : FullHigh.Rule := .corner [⟨⟨8512355814004224,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10190678536537856,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28410963056872448,[2, 7, 10, 1, 11, 8, 3, 5, 4, 0, 9, 6]⟩,(.cut 1 7 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal)) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11710666340572416,[12, 0, 9, 6, 2, 7, 1]⟩,(.cut 3 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11980331702734592,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1252598587206400,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR08R : EfficientHigh.check ruleR08R boxR08R = true := by decide +kernel

theorem areaR08R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR08R boxR08R).symm.trans geometryR08R) hit)

theorem areaR08 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR08) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR08 2 hit with left | right
  · exact areaR08L p w left
  · exact areaR08R p w right

theorem source_R08 : hybridView.lookup (768,28383,1,0) = some boxR08 := by native_decide

def boxR09 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09L : FullHigh.Rule := .corner [⟨⟨8512355814004224,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10190678536537856,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28410963056872448,[2, 7, 10, 1, 11, 8, 3, 5, 4, 0, 9, 6]⟩,(.cut 1 7 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal)) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11710666340572416,[12, 0, 9, 6, 2, 7, 1]⟩,(.cut 3 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11980331702734592,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1252598587206400,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR09L : EfficientHigh.check ruleR09L boxR09L = true := by decide +kernel

theorem areaR09L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09L boxR09L).symm.trans geometryR09L) hit)

def boxR09R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR09RL : FullHigh.Rule := .corner [⟨⟨8512355814004224,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10190678536537856,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28410963056872448,[2, 7, 10, 1, 11, 8, 3, 5, 4, 0, 9, 6]⟩,(.cut 1 7 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal)) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11710666340572416,[12, 0, 9, 6, 2, 7, 1]⟩,(.cut 3 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11980331702734592,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1252598587206400,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,3) .done (.branch (1,3) .done .done)) .done)

theorem geometryR09RL : EfficientHigh.check ruleR09RL boxR09RL = true := by decide +kernel

theorem areaR09RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RL boxR09RL).symm.trans geometryR09RL) hit)

def boxR09RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR09RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-5439393586742557,-4079545190056918),(-4305441243766195,-2152720621883098)]

def ruleR09RRL : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

theorem geometryR09RRL : EfficientHigh.check ruleR09RRL boxR09RRL = true := by decide +kernel

theorem areaR09RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR09RRL boxR09RRL).symm.trans geometryR09RRL) hit)

def boxR09RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-4079545190056918,-2719696793371279),(-4305441243766195,-2152720621883098)]

theorem exactR09RRR : native3View.lookup (768,28383,0,0) = some boxR09RRR := by native_decide

theorem areaR09RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28383,0,0),boxR09RRR,exactR09RRR,hit⟩

theorem areaR09RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09RR 7 hit with left | right
  · exact areaR09RRL p w left
  · exact areaR09RRR p w right

theorem areaR09R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09R 3 hit with left | right
  · exact areaR09RL p w left
  · exact areaR09RR p w right

theorem areaR09 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR09) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR09 2 hit with left | right
  · exact areaR09L p w left
  · exact areaR09R p w right

theorem source_R09 : hybridView.lookup (768,28383,2,0) = some boxR09 := by native_decide

def boxR10 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR10L : FullHigh.Rule := .corner [⟨⟨8512355814004224,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10190678536537856,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28410963056872448,[2, 7, 10, 1, 11, 8, 3, 5, 4, 0, 9, 6]⟩,(.cut 1 7 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal)) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11710666340572416,[12, 0, 9, 6, 2, 7, 1]⟩,(.cut 3 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11980331702734592,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1252598587206400,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] .done

theorem geometryR10L : EfficientHigh.check ruleR10L boxR10L = true := by decide +kernel

theorem areaR10L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10L boxR10L).symm.trans geometryR10L) hit)

def boxR10R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR10RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR10RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR10RLL : FullHigh.Rule := .corner [⟨⟨8512355814004224,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10190678536537856,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28410963056872448,[2, 7, 10, 1, 11, 8, 3, 5, 4, 0, 9, 6]⟩,(.cut 1 7 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal)) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11710666340572416,[12, 0, 9, 6, 2, 7, 1]⟩,(.cut 3 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11980331702734592,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1252598587206400,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,3) .done (.branch (1,3) .done .done)) .done)

theorem geometryR10RLL : EfficientHigh.check ruleR10RLL boxR10RLL = true := by decide +kernel

theorem areaR10RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RLL boxR10RLL).symm.trans geometryR10RLL) hit)

def boxR10RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR10RLR : native3View.lookup (768,28383,1,0) = some boxR10RLR := by native_decide

theorem areaR10RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28383,1,0),boxR10RLR,exactR10RLR,hit⟩

theorem areaR10RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RL 3 hit with left | right
  · exact areaR10RLL p w left
  · exact areaR10RLR p w right

def boxR10RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR10RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR10RRL : FullHigh.Rule := .corner [⟨⟨8512355814004224,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0, 9]⟩,(.cut 0 6 true (.side 2 true) (.cut 2 6 true (.side 10 true) .terminal .terminal) (.cut 1 5 true (.side 4 true) .terminal .terminal))⟩,⟨⟨10190678536537856,[6, 2, 7, 10, 1, 11, 8, 5, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 3 true (.side 5 true) .terminal .terminal))⟩,⟨⟨28410963056872448,[2, 7, 10, 1, 11, 8, 3, 5, 4, 0, 9, 6]⟩,(.cut 1 7 true (.side 10 true) (.cut 1 3 true (.side 1 true) .terminal (.cut 0 4 true (.side 8 true) .terminal .terminal)) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨11710666340572416,[12, 0, 9, 6, 2, 7, 1]⟩,(.cut 3 6 true (.side 2 true) .terminal .terminal)⟩,⟨⟨11980331702734592,[6, 2, 7, 10, 1, 11, 8, 4, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨1252598587206400,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩] (.branch (1,0) (.branch (2,3) .done (.branch (1,3) .done (.branch (1,1) .done .done))) .done)

theorem geometryR10RRL : EfficientHigh.check ruleR10RRL boxR10RRL = true := by decide +kernel

theorem areaR10RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR10RRL boxR10RRL).symm.trans geometryR10RRL) hit)

def boxR10RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-13598483966856393,-12238635570170754),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR10RRR : native3View.lookup (768,28383,2,0) = some boxR10RRR := by native_decide

theorem areaR10RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28383,2,0),boxR10RRR,exactR10RRR,hit⟩

theorem areaR10RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR10RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR10RR 3 hit with left | right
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

theorem source_R10 : hybridView.lookup (768,28383,3,0) = some boxR10 := by native_decide

def boxR11 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR11L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(0,3537118876014220),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR11L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 10, 1, 12, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal (.cut 2 5 true (.side 12 true) .terminal .terminal))⟩] .done

theorem geometryR11L : EfficientHigh.check ruleR11L boxR11L = true := by decide +kernel

theorem areaR11L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11L boxR11L).symm.trans geometryR11L) hit)

def boxR11R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(3537118876014220,7074237752028440),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR11R : FullHigh.Rule := .corner [⟨⟨30781396044697856,[7, 10, 1, 11, 8, 3, 5, 4, 0, 9, 6, 2]⟩,(.cut 0 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4664111319864832,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 3 5 true (.side 2 true) .terminal (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7653174356111360,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10122805425952512,[7, 1, 8, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6980422036453888,[10, 1, 11, 8, 4, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 4 true) (.cut 0 4 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8989469981588480,[7, 10, 1, 11, 8, 5, 4, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2866214873259008,[7, 1, 11, 12, 0, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR11R : EfficientHigh.check ruleR11R boxR11R = true := by decide +kernel

theorem areaR11R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR11R boxR11R).symm.trans geometryR11R) hit)

theorem areaR11 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR11) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR11 2 hit with left | right
  · exact areaR11L p w left
  · exact areaR11R p w right

theorem source_R11 : hybridView.lookup (768,28385,0,0) = some boxR11 := by native_decide

def boxR12 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR12L : FullHigh.Rule := .corner [⟨⟨30781396044697856,[7, 10, 1, 11, 8, 3, 5, 4, 0, 9, 6, 2]⟩,(.cut 0 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4664111319864832,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 3 5 true (.side 2 true) .terminal (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7653174356111360,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10122805425952512,[7, 1, 8, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6980422036453888,[10, 1, 11, 8, 4, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 4 true) (.cut 0 4 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8989469981588480,[7, 10, 1, 11, 8, 5, 4, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2866214873259008,[7, 1, 11, 12, 0, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR12L : EfficientHigh.check ruleR12L boxR12L = true := by decide +kernel

theorem areaR12L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12L boxR12L).symm.trans geometryR12L) hit)

def boxR12R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def boxR12RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR12RL : FullHigh.Rule := .corner [⟨⟨30781396044697856,[7, 10, 1, 11, 8, 3, 5, 4, 0, 9, 6, 2]⟩,(.cut 0 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4664111319864832,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 3 5 true (.side 2 true) .terminal (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7653174356111360,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10122805425952512,[7, 1, 8, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6980422036453888,[10, 1, 11, 8, 4, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 4 true) (.cut 0 4 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8989469981588480,[7, 10, 1, 11, 8, 5, 4, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2866214873259008,[7, 1, 11, 12, 0, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) .done (.branch (1,0) (.branch (1,3) .done .done) .done))

theorem geometryR12RL : EfficientHigh.check ruleR12RL boxR12RL = true := by decide +kernel

theorem areaR12RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR12RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR12RL boxR12RL).symm.trans geometryR12RL) hit)

def boxR12RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-4305441243766195,-2152720621883098)]

def ruleR12RR : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 7, 1, 11, 4]⟩,.terminal⟩] .done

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
  rcases closedChildren_cover (nativeCoord p) boxR12 2 hit with left | right
  · exact areaR12L p w left
  · exact areaR12R p w right

theorem source_R12 : hybridView.lookup (768,28385,1,0) = some boxR12 := by native_decide

def boxR13 : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13L : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def ruleR13L : FullHigh.Rule := .corner [⟨⟨30781396044697856,[7, 10, 1, 11, 8, 3, 5, 4, 0, 9, 6, 2]⟩,(.cut 0 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4664111319864832,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 3 5 true (.side 2 true) .terminal (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7653174356111360,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10122805425952512,[7, 1, 8, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6980422036453888,[10, 1, 11, 8, 4, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 4 true) (.cut 0 4 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8989469981588480,[7, 10, 1, 11, 8, 5, 4, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2866214873259008,[7, 1, 11, 12, 0, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] .done

theorem geometryR13L : EfficientHigh.check ruleR13L boxR13L = true := by decide +kernel

theorem areaR13L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13L boxR13L).symm.trans geometryR13L) hit)

def boxR13R : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-4305441243766195,-2152720621883098)]

def boxR13RL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def boxR13RLL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

def ruleR13RLL : FullHigh.Rule := .corner [⟨⟨30781396044697856,[7, 10, 1, 11, 8, 3, 5, 4, 0, 9, 6, 2]⟩,(.cut 0 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4664111319864832,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 3 5 true (.side 2 true) .terminal (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7653174356111360,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10122805425952512,[7, 1, 8, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6980422036453888,[10, 1, 11, 8, 4, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 4 true) (.cut 0 4 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8989469981588480,[7, 10, 1, 11, 8, 5, 4, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2866214873259008,[7, 1, 11, 12, 0, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) .done (.branch (1,0) (.branch (1,3) .done .done) .done))

theorem geometryR13RLL : EfficientHigh.check ruleR13RLL boxR13RLL = true := by decide +kernel

theorem areaR13RLL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RLL boxR13RLL).symm.trans geometryR13RLL) hit)

def boxR13RLR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-4305441243766195,-2152720621883098)]

theorem exactR13RLR : native3View.lookup (768,28385,0,0) = some boxR13RLR := by native_decide

theorem areaR13RLR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RLR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28385,0,0),boxR13RLR,exactR13RLR,hit⟩

theorem areaR13RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RL 3 hit with left | right
  · exact areaR13RLL p w left
  · exact areaR13RLR p w right

def boxR13RR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def boxR13RRL : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

def ruleR13RRL : FullHigh.Rule := .corner [⟨⟨30781396044697856,[7, 10, 1, 11, 8, 3, 5, 4, 0, 9, 6, 2]⟩,(.cut 0 6 true (.side 10 true) (.cut 0 4 true (.side 10 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨4664111319864832,[12, 0, 9, 6, 2, 7, 10, 1]⟩,(.cut 3 5 true (.side 2 true) .terminal (.cut 3 6 true (.side 0 true) .terminal .terminal))⟩,⟨⟨7653174356111360,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨10122805425952512,[7, 1, 8, 12, 0, 9, 6, 2]⟩,(.cut 2 6 true (.side 12 true) .terminal .terminal)⟩,⟨⟨6980422036453888,[10, 1, 11, 8, 4, 0, 9, 6, 2, 7]⟩,(.cut 3 8 true (.side 4 true) (.cut 0 4 true (.side 4 true) .terminal .terminal) (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨8989469981588480,[7, 10, 1, 11, 8, 5, 4, 0, 9, 6, 2]⟩,(.cut 0 5 true (.side 10 true) (.cut 1 4 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 4 true) .terminal .terminal))⟩,⟨⟨2866214873259008,[7, 1, 11, 12, 0, 6, 2]⟩,(.cut 0 5 true (.side 1 true) (.cut 3 5 true (.side 0 true) .terminal .terminal) .terminal)⟩] (.branch (2,3) .done (.branch (1,0) (.branch (1,3) (.branch (0,0) .done .done) .done) .done))

theorem geometryR13RRL : EfficientHigh.check ruleR13RRL boxR13RRL = true := by decide +kernel

theorem areaR13RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR13RRL boxR13RRL).symm.trans geometryR13RRL) hit)

def boxR13RRR : Box := [(73100456770960552,75458536021636699),(346637649849393573,348406209287400683),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-12238635570170754,-10878787173485114),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-4305441243766195,-2152720621883098)]

theorem exactR13RRR : native3View.lookup (768,28385,1,0) = some boxR13RRR := by native_decide

theorem areaR13RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28385,1,0),boxR13RRR,exactR13RRR,hit⟩

theorem areaR13RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR13RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR13RR 3 hit with left | right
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

theorem source_R13 : hybridView.lookup (768,28385,2,0) = some boxR13 := by native_decide

def boxR14 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-4305441243766195)]

def boxR14L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-8610882487532389,-6458161865649292)]

def ruleR14L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.cut 0 4 true (.side 9 true) .terminal .terminal)⟩] .done

theorem geometryR14L : EfficientHigh.check ruleR14L boxR14L = true := by decide +kernel

theorem areaR14L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14L boxR14L).symm.trans geometryR14L) hit)

def boxR14R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR14RL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def ruleR14RL : FullHigh.Rule := .corner [⟨⟨11175369744759808,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨19671935652423168,[6, 2, 7, 10, 1, 11, 8, 12, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10008433526238976,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11426463466343680,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19775391648162304,[6, 2, 7, 10, 1, 11, 8, 5, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR14RL : EfficientHigh.check ruleR14RL boxR14RL = true := by decide +kernel

theorem areaR14RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR14RL boxR14RL).symm.trans geometryR14RL) hit)

def boxR14RR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

def boxR14RRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-17678029156913310),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR14RRL : native3View.lookup (768,28386,0,0) = some boxR14RRL := by native_decide

theorem areaR14RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28386,0,0),boxR14RRL,exactR14RRL,hit⟩

def boxR14RRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-17678029156913310,-16318180760227671),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-5439393586742557,-2719696793371279),(-6458161865649292,-4305441243766195)]

theorem exactR14RRR : native3View.lookup (768,28386,1,0) = some boxR14RRR := by native_decide

theorem areaR14RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28386,1,0),boxR14RRR,exactR14RRR,hit⟩

theorem areaR14RR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14RR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14RR 3 hit with left | right
  · exact areaR14RRL p w left
  · exact areaR14RRR p w right

theorem areaR14R (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14R) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14R 2 hit with left | right
  · exact areaR14RL p w left
  · exact areaR14RR p w right

theorem areaR14 (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR14) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) := by
  rcases closedChildren_cover (nativeCoord p) boxR14 8 hit with left | right
  · exact areaR14L p w left
  · exact areaR14R p w right

theorem source_R14 : hybridView.lookup (768,28386,0,0) = some boxR14 := by native_decide

def boxR15 : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-4305441243766195)]

def boxR15L : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-8610882487532389,-6458161865649292)]

def ruleR15L : FullHigh.Rule := .corner [⟨⟨72057594037927936,[0, 9, 6, 2, 10, 1, 8, 4]⟩,(.rotate 4 .terminal)⟩] .done

theorem geometryR15L : EfficientHigh.check ruleR15L boxR15L = true := by decide +kernel

theorem areaR15L (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15L) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15L boxR15L).symm.trans geometryR15L) hit)

def boxR15R : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR15RL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(7074237752028440,10611356628042660),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def ruleR15RL : FullHigh.Rule := .corner [⟨⟨11175369744759808,[0, 9, 6, 2, 7, 10, 1, 3, 4]⟩,(.cut 2 7 true (.side 2 true) (.cut 2 5 true (.side 10 true) .terminal .terminal) .terminal)⟩,⟨⟨19671935652423168,[6, 2, 7, 10, 1, 11, 8, 12, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 12 true) .terminal .terminal))⟩,⟨⟨10008433526238976,[6, 2, 7, 10, 1, 11, 8, 4, 0]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) .terminal)⟩,⟨⟨11426463466343680,[7, 1, 11, 8, 4, 0, 9, 6, 2]⟩,(.cut 3 7 true (.side 4 true) .terminal (.cut 2 5 true (.side 1 true) .terminal .terminal))⟩,⟨⟨19775391648162304,[6, 2, 7, 10, 1, 11, 8, 5, 0, 9]⟩,(.cut 1 6 true (.side 7 true) (.cut 2 5 true (.side 1 true) .terminal .terminal) (.cut 0 4 true (.side 5 true) .terminal .terminal))⟩] .done

theorem geometryR15RL : EfficientHigh.check ruleR15RL boxR15RL = true := by decide +kernel

theorem areaR15RL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inl (FullHigh.rule_strict _ _ _ _ ((EfficientHigh.check_eq ruleR15RL boxR15RL).symm.trans geometryR15RL) hit)

def boxR15RR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,0),(-6458161865649292,-4305441243766195)]

def boxR15RRL : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-2719696793371279,-1359848396685640),(-6458161865649292,-4305441243766195)]

theorem exactR15RRL : native3View.lookup (768,28386,2,0) = some boxR15RRL := by native_decide

theorem areaR15RRL (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRL) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28386,2,0),boxR15RRL,exactR15RRL,hit⟩

def boxR15RRR : Box := [(73100456770960552,75458536021636699),(348406209287400683,350174768725407793),(10611356628042660,14148475504056880),(-19037877553598949,-16318180760227671),(-9687242798473938,-9149062643003164),(-16318180760227671,-14958332363542032),(-11301783264886261,-10763603109415486),(-1359848396685640,0),(-6458161865649292,-4305441243766195)]

theorem exactR15RRR : native3View.lookup (768,28386,3,0) = some boxR15RRR := by native_decide

theorem areaR15RRR (p : Placement) (w : ℂ ≃ᵢ ℂ)
    (hit : Endpoint.NativeInside p boxR15RRR) : U4 < normArea5 p w ∨ native3View.has (nativeCoord p) :=
  .inr ⟨(768,28386,3,0),boxR15RRR,exactR15RRR,hit⟩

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
  rcases closedChildren_cover (nativeCoord p) boxR15 8 hit with left | right
  · exact areaR15L p w left
  · exact areaR15R p w right

theorem source_R15 : hybridView.lookup (768,28386,1,0) = some boxR15 := by native_decide
end FifthStrict.CloudMiddle.Native3P0768B314
